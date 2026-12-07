# A Relaxed-Inertial Forward-Backward-Forward Algorithm for Stochastic Generalized Nash Equilibrium Seeking

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl**, *"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking"*, `arXiv:2103.13115v1` (`Fast-main_v8.tex`).

## Formalization Notes

The notes below record formalization notes identified in `arXiv:2103.13115v1` — Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking"* (`Fast-main_v8.tex`) — during Lean 4 formalization, together with their compiling genuine-carrier counterexamples in `Papers/arxiv_2103_13115/ErrataCounterexamples.lean` and their verified repairs.

---

### 1. Inverted Step-Size Spectral Interval in Theorem 1

- **Location**: Section III, Theorem 1 (`Fast-main_v8.tex`, line 826).
- **Statement in `arXiv:2103.13115v1`**: Theorem 1 assumes $0 < \nu < 1$ and
  $$\lambda_{\min}(\Psi) \in \left(0, \frac{1 - \nu}{2\ell_V}\right),$$
  where $\Psi = \mathrm{diag}(\boldsymbol{\gamma}^{-1}, \boldsymbol{\sigma}^{-1}, \boldsymbol{\tau}^{-1})$ (Eq. (18), line 805).
- **Mathematical issue**: Because $\Psi$ stores the *inverse* step sizes $(\gamma_i^{-1}, \sigma_i^{-1}, \tau_i^{-1})$ while $\Psi^{-1} = \mathrm{diag}(\boldsymbol{\gamma}, \boldsymbol{\sigma}, \boldsymbol{\tau})$ stores the step sizes themselves, the preconditioned Lipschitz constant of $V$ is $\ell_{V,\Psi} = \ell_V / \lambda_{\min}(\Psi)$ (line 821). In the proof of Lemma 5 (line 1186), multiplying both sides by $\frac{\rho_k (1 - \nu - 2\ell_{V,\Psi})}{1 + \ell_{V,\Psi}}$ requires $1 - \nu - 2\ell_{V,\Psi} \ge 0$, i.e., $\lambda_{\max}(\Psi^{-1}) = \lambda_{\min}(\Psi)^{-1} \le \frac{1 - \nu}{2\ell_V}$, equivalently
  $$\lambda_{\min}(\Psi) \ge \frac{2\ell_V}{1 - \nu}\quad\left(\text{strictly, } \lambda_{\min}(\Psi) > \frac{2\ell_V}{1 - \nu}\right).$$
  The interval $\bigl(0, \frac{1 - \nu}{2\ell_V}\bigr)$ in line 826 places this upper bound on $\lambda_{\min}(\Psi)$ instead of $\lambda_{\max}(\Psi^{-1})$, forcing arbitrarily large primal-dual step sizes $\gamma_i, \sigma_i, \tau_i > \frac{2\ell_V}{1 - \nu}$ under which the forward-backward-forward extrapolation step is expansive and can diverge to $+\infty$.
- **Compiling counterexample**: `Papers.arxiv_2103_13115.counterexample_theorem1_literal_minEigenvalue_interval` (`ErrataCounterexamples.lean`) constructs a two-player coupled composite game (`N = 2`, `d = ![1, 1]`, `m = 1`) with $f_i(\mathbf{u}) = \frac{1}{2}\|u_i\|^2$ ($\ell = 1$), $g_i = \delta_{\overline{B}(0, 1)}$, $D_i = 0$, $b_i = 1$, and symmetric irreducible communication matrix $\mathbf{W} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\|\mathbf{L}\| = 2$, so $\ell_V = 5$) with unique variational GNE $\mathbf{u}^\star = 0$. Setting $\nu = \frac{1}{2}$, $\gamma_i = \sigma_i = \tau_i = 100$ ($\lambda_{\min}(\Psi) = \frac{1}{100} \in (0, \frac{1 - \nu}{2\ell_V}) = (0, \frac{1}{20})$), and $\alpha_k = \bar{\alpha} = \frac{1}{2}$ satisfies Standing Assumptions 1–7 and every literal hypothesis of Theorem 1, yet player $0$'s primal iterate diverges to $+\infty$ rather than converging to a variational GNE.
- **Verified repair**: `Papers.arxiv_2103_13115.risfbf_tendsto_zeroSet_rv`, `Papers.arxiv_2103_13115.risfbf_tendsto_isVariationalGNE`, and `Papers.arxiv_2103_13115.risfbf_tendsto_isGNE` (`Convergence.lean`) prove almost-sure global convergence under the intended step-size condition $\frac{2\ell_V}{1 - \nu} < \lambda_{\min}(\Psi)$ (and up to the sharp boundary $\frac{2\ell_V}{1 - \nu} \le \lambda_{\min}(\Psi)$). Note also that while Section V.B (lines 1238–1264) analyzes $H_k(p)$ under an auxiliary non-decreasing assumption on $(\alpha_k)_k$ and uses a step-difference coefficient $\delta_k$ (line 1264) whose coefficient vanishes when $\alpha_k = \bar{\alpha}$, Theorem 1's general hypothesis $0 < \alpha_k \le \bar{\alpha} < 1$ holds as stated without requiring monotonicity on $(\alpha_k)_k$ and with strict step-difference dissipation at $\alpha_k = \bar{\alpha}$, established in `InertialLyapunov.lean` and `Convergence.lean` via the anchored Lyapunov functional `anchoredLyapunovE` at slack parameter $\nu / 2$.

---

### 2. Omitted $\Psi$-Norm Subscript on $r_\Psi(x)$ in Section V.A and Lemma 4

- **Location**: Section V.A, residual definition and Lemma 4 (`Fast-main_v8.tex`, lines 1007, 1043, 1049–1051).
- **Statement in `arXiv:2103.13115v1`**: Line 1007 defines $r_\Psi(x) = \|x - \mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\|$ without a $\Psi$-subscript on the norm, and Lemma 4 states $-\|Z_k - Y_k\|_\Psi^2 \le \|U_k\|_{\Psi^{-1}}^2 - \frac{1}{2} r_\Psi^2(Z_k)$, whose proof writes $\frac{1}{2} r_\Psi^2(Z_k) = \frac{1}{2}\|Z_k - \mathrm{J}_{\Psi^{-1} T}(Z_k - \Psi^{-1} V(Z_k))\|^2 \le \|Z_k - Y_k\|_\Psi^2 + \|\mathrm{J}_{\Psi^{-1} T}(Z_k - \Psi^{-1}\mathcal{A}_k) - \mathrm{J}_{\Psi^{-1} T}(Z_k - \Psi^{-1} V(Z_k))\|_\Psi^2$ (lines 1049–1052).
- **Mathematical issue**: The triangle-inequality step at lines 1049–1052 requires $r_\Psi(x)$ to be measured in the $\Psi$-weighted norm $\|x - \mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\|_\Psi$ (`metricResidualPsi`), not the unweighted Euclidean norm (`euclResidualPsi`). When $\frac{2\ell_V}{1 - \nu} < \lambda_{\min}(\Psi) < 1$, the unweighted Euclidean norm exceeds the $\Psi$-norm by $\lambda_{\min}(\Psi)^{-1/2} > 1$, so the inequality with factor $\frac{1}{2}$ in Lemma 4 need not hold.
- **Compiling counterexample**: `Papers.arxiv_2103_13115.counterexample_lemma4_unweighted_euclResidualPsi` (`ErrataCounterexamples.lean`) exhibits a two-player game `errataSmallCouplingGame` ($f_i(\mathbf{u}) = \frac{1}{200}\|u_i\|^2$, $\ell = \frac{1}{100} > 0$) and irreducible graph `errataScaledGraph` ($\|\mathbf{L}\| = \frac{1}{50}$, $\ell_V = \frac{1}{20}$) satisfying Standing Assumptions 1–7 and the repaired step-size condition $\frac{2\ell_V}{1 - \nu} = \frac{1}{5} < \frac{1}{4} = \lambda_{\min}(\Psi)$ ($\gamma_i = \sigma_i = \tau_i = 4$), at which $-\|z_0 - y_0\|_\Psi^2 = -\frac{1}{4} > -\frac{1}{2} = \|u_{\mathrm{err}}\|_{\Psi^{-1}}^2 - \frac{1}{2} \|z_0 - \mathrm{J}_{\Psi^{-1} T}(z_0 - \Psi^{-1} V(z_0))\|^2$.
- **Verified repair**: `Papers.arxiv_2103_13115.neg_metricNorm_sub_warpedResolvent_sq_le` (`FundamentalRecursion.lean`) and `Papers.arxiv_2103_13115.stochastic_lemma_yzg` (`Convergence.lean`) prove Lemma 4 for the $\Psi$-weighted residual `metricResidualPsi`.

---

### 3. Omitted $\Psi^{-1}$-Norm Subscript on $\|\mathtt{e}_k\|^2$ in Eq. (20) (Section V.B, Lemma 5)

- **Location**: Section V.B, Eq. (20) and Lemma 5 (`Fast-main_v8.tex`, line 1091 vs. lines 1120–1218).
- **Statement in `arXiv:2103.13115v1`**: Line 1091 defines
  $$\Delta M_k := \frac{(3 - \nu)\rho_k}{1 + \ell_{V,\Psi}} \|\mathtt{e}_k\|^2 + \nu \rho_k \|U_k\|_{\Psi^{-1}}^2$$
  without a $\Psi^{-1}$-subscript on $\|\mathtt{e}_k\|^2$, whereas the proof of Lemma 5 (lines 1120, 1124, 1149, 1154, 1168, 1174, 1180, 1184, 1190, 1195, 1201, and 1218) consistently derives and substitutes $\frac{(3 - \nu)\rho_k}{1 + \ell_{V,\Psi}} \|\mathtt{e}_k\|_{\Psi^{-1}}^2$.
- **Mathematical issue**: When $\frac{2\ell_V}{1 - \nu} < \lambda_{\min}(\Psi) < 1$, $\Psi^{-1}$ has eigenvalues $\lambda_{\min}(\Psi)^{-1} > 1$, so $\|\mathtt{e}_k\|_{\Psi^{-1}}^2 > \|\mathtt{e}_k\|^2$ and the Fundamental Recursion of Lemma 5 does not hold if $\Delta M_k$ is evaluated with the unweighted Euclidean norm $\|\mathtt{e}_k\|^2$.
- **Compiling counterexample**: `Papers.arxiv_2103_13115.counterexample_lemma5_unweighted_combinedErr_norm` (`ErrataCounterexamples.lean`) constructs a genuine stochastic instance on $(\mathrm{Fin}\,3 \times \mathrm{Fin}\,3, \mathbb{P})$ with `errataSmallCouplingGame` ($\ell = \frac{1}{100} > 0$) satisfying Standing Assumptions 1–7 and $\frac{2\ell_V}{1 - \nu} = \frac{1}{5} < \frac{1}{4} = \lambda_{\min}(\Psi)$ on which Lemma 5 at $k = 0$ fails on an event of positive probability $\frac{1}{9}$ when $\|\mathtt{e}_0\|^2$ is unweighted.
- **Verified repair**: `Papers.arxiv_2103_13115.fundamentalDeltaM`, `Papers.arxiv_2103_13115.fundamental_recursion` (`FundamentalRecursion.lean`), and `Papers.arxiv_2103_13115.risfbfDeltaM`, `Papers.arxiv_2103_13115.stochastic_fundamental_recursion` (`Convergence.lean`) use the $\Psi^{-1}$-weighted norm $\|\mathtt{e}_k\|_{\Psi^{-1}}^2$ matching lines 1120–1218 of the proof.

---

### 4. Index, Subscript, and Sign Discrepancies in Algorithm 1 vs. Eq. (17)

- **Location**: Section III, Algorithm 1 (`Fast-main_v8.tex`, lines 762–783) vs. Eq. (17) (lines 794–798, `arXiv:2103.13115v1`).
- **Statement in `arXiv:2103.13115v1`**:
  - Step (1) (lines 762–764) writes $\alpha$ without subscript $k$ (matching $\alpha_k$ in line 794 only when the inertial sequence is constant).
  - Step (2) writes $\lambda_{i,k}$ instead of $\lambda^{\mathrm{in}}_{i,k}$ inside the $u^{\mathrm{md}}_{i,k}$ update (line 769), writes $+\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{j,k} - \lambda^{\mathrm{md}}_{i,k})$ forward-referencing $\lambda^{\mathrm{md}}_{i,k}$ inside the $\mu^{\mathrm{md}}_{i,k}$ update (line 770) rather than $-\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{i,k} - \lambda^{\mathrm{in}}_{j,k})$, and drops the agent subscript $i$ on $\tau$ (line 772).
  - Step (3) (lines 781–782) reverses the signs on $\tau_i D_i(u^{\mathrm{in}}_{i,k} - u^{\mathrm{md}}_{i,k})$ and $-\tau_i \sum_{j \in \mathcal{N}_i^\lambda} w_{i,j}[(\mu^{\mathrm{md}}_{i,k} - \mu^{\mathrm{md}}_{j,k}) - (\mu^{\mathrm{in}}_{i,k} - \mu^{\mathrm{in}}_{j,k})]$ in $\lambda_{i,k+1}$ relative to $Y_k - \Psi^{-1}(\hat{V}_k(Y_k, \eta_k) - \hat{V}_k(Z_k, \xi_k))$ in Eq. (17) (line 797), alongside minor delimiter typos at lines 778 and 781.
- **Mathematical issue**: Expanding Eq. (17) using $\Psi^{-1} = \mathrm{diag}(\boldsymbol{\gamma}, \boldsymbol{\sigma}, \boldsymbol{\tau})$ and $V$ requires $\lambda^{\mathrm{in}}_{i,k}$ in $u^{\mathrm{md}}_{i,k}$, $-\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{i,k} - \lambda^{\mathrm{in}}_{j,k})$ in $\mu^{\mathrm{md}}_{i,k}$, agent-specific $\tau_i$ in $\lambda^{\mathrm{md}}_{i,k}$, and $+\tau_i D_i(u^{\mathrm{md}}_{i,k} - u^{\mathrm{in}}_{i,k}) + \tau_i \sum_j w_{i,j}[(\mu^{\mathrm{md}}_{i,k} - \mu^{\mathrm{md}}_{j,k}) - (\mu^{\mathrm{in}}_{i,k} - \mu^{\mathrm{in}}_{j,k})]$ in $\lambda_{i,k+1}$. Following the literal display of lines 769–783 produces an algorithm whose iterates already diverge from Eq. (17) at round $k = 0$.
- **Compiling counterexample**: `Papers.arxiv_2103_13115.counterexample_algorithm1_display_vs_eq_alg2` (`ErrataCounterexamples.lean`) instantiates `twoPlayerBenchmarkGame` ($\ell = 2 > 0$, $D_i \neq 0$) and `errataSwapGraph` under Standing Assumptions 1–7, $\frac{2\ell_V}{1 - \nu} \le 28 < 30 = \lambda_{\min}(\Psi)$ (`alg1ErrataStepSizes`, $\nu = \frac{1}{2}$), $\alpha_k = \bar{\alpha} = \frac{1}{2}$, and nonnegative initial dual multipliers $\lambda_{0,0} = 2e_0$, $\lambda_{1,0} = 0$, proving at $k = 0$ that `alg1LiteralUMd` ($0$ vs. $-\frac{1}{30}\mathbf{1}_0$) and `alg1LiteralMuMd` ($-\frac{173}{1800}e_0$ vs. $-\frac{1}{10}e_0$) differ from Eq. (17), and that `alg1LiteralLamNext` differs from `dualProj_risfbfX_succ` both when applied to the Eq. (17) midpoint $Y_0$ and when applied to the literal Step (2) midpoint.
- **Verified repair**: `StochasticAlgorithm.lean` formalizes the analyzed operator recursion Eq. (17) (`risfbfX`, `risfbfZ`, `risfbfY`) and proves its consistent agentwise Step (1)–(3) decompositions (`primalProj_risfbfZ`, `auxProj_risfbfZ`, `dualProj_risfbfZ`, `primalProj_risfbfY`, `auxProj_risfbfY`, `dualProj_risfbfY`, `primalProj_risfbfX_succ`, `auxProj_risfbfX_succ`, `dualProj_risfbfX_succ`), under which `Convergence.lean` proves global almost-sure convergence in Theorem 1.

## Source & Attribution

- **Title**: *A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking*
- **Author(s)**: Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl
- **Copyright**: Copyright © 2021 Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13115 (`arXiv:2103.13115v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in `Papers/arxiv_2103_13115/` resides inside `namespace Papers.arxiv_2103_13115` and is exported through `Papers/arxiv_2103_13115.lean`.
- **Mathematical coverage**: Covers all mathematical definitions, standing assumptions, remarks, lemmas, propositions, and theorems of `arXiv:2103.13115v1` (Sections II.A–II.C, III, and V.A–V.B). Section IV (lines 840–935) reports empirical Monte Carlo plots on randomly generated networked Cournot instances rather than mathematical theorems; its time-varying inertial schedule $\alpha_k = \bar{\alpha}\bigl(1 - \frac{1}{k+2}\bigr)$ is instantiated on a concrete nonzero-variance i.i.d. mini-batch benchmark in `StochasticBenchmark.lean`.
- **Formalization notes**: Four mathematical notation/bound discrepancies in `arXiv:2103.13115v1` (the inverted step-size interval in Theorem 1, the omitted $\Psi$-norm subscript on $r_\Psi$ in Lemma 4, the omitted $\Psi^{-1}$-norm subscript on $\|\mathtt{e}_k\|^2$ in Eq. (20), and index/subscript/sign discrepancies in the literal Algorithm 1 display vs. Eq. (17)) are documented with compiling genuine-carrier counterexamples and sharp amended theorems; see `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Architecture

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| `Papers/arxiv_2103_13115/Defs.lean` | 665 | Section II.A Euclidean strategy/coupling spaces, `ProperCone.nonnegOrthant` normal-cone complementarity, `CoupledCompositeGame`, feasible correspondences, pseudogradient, Standing Assumptions 1–4 |
| `Papers/arxiv_2103_13115/GameEquilibrium.lean` | 616 | Section II.A `IsGNE`, `IsKKTVariationalPair`, `IsVariationalGNE`, KKT sufficiency, and v-GNE existence via Brouwer's fixed-point theorem and Slater separation |
| `Papers/arxiv_2103_13115/BenchmarkGame.lean` | 300 | Section II.A non-degenerate two-player coupled composite game jointly satisfying Standing Assumptions 1–4 |
| `Papers/arxiv_2103_13115/PrimalDualSpace.lean` | 755 | Sections II.B, III & V.A primal-dual Hilbert space $\mathsf{X}$, Standing Assumption 5, weighted/tensorized Laplacians $\mathbf{L}, \bar{\mathbf{L}}$, splitting operators $V = V_1 + V_2$ and $T$, preconditioning $\Psi, \Psi^{-1}$, `warpedResolvent`, residuals |
| `Papers/arxiv_2103_13115/OperatorSplitting.lean` | 704 | Section II.B Laplacian quadratic/nullspace/norm/range theorems, **Lemma 1**, and **Proposition 1** ($\mathrm{zer}(V + T)$ vs. v-GNE correspondence) |
| `Papers/arxiv_2103_13115/PreconditionedMetric.lean` | 621 | Sections III & V.A metric-operator bounds for $\Psi, \Psi^{-1}$, $\ell_{V,\Psi}$ transfer, agentwise proximal/`ProperCone.proj` evaluation and $\Psi$-firm nonexpansiveness of $\mathrm{J}_{\Psi^{-1} T}$, residual zero-set equivalence |
| `Papers/arxiv_2103_13115/InertialLyapunov.lean` | 916 | Section V.A **Lemma 2**, Section V.B `risfbfRho`, monotone-schedule Lyapunov $H_k(p)$, general-$\alpha_k$ anchored Lyapunov $\mathcal{E}_k(p)$, and deterministic sample-path Opial convergence |
| `Papers/arxiv_2103_13115/StochasticAlgorithm.lean` | 1,356 | Sections II.C, III & V.A expectation smooth costs Eq. (9), mini-batch estimator Eq. (10), Standing Assumption 6, **Algorithm 1** & Eq. (17), **Remark 2** (`SFBF`), filtrations $\mathcal{F}_k, \mathcal{G}_k$, Standing Assumption 7, $L^2(\mathbb{P})$ propagation, and **Remark 1** |
| `Papers/arxiv_2103_13115/FundamentalRecursion.lean` | 511 | Sections III, V.A & V.B $\Psi$-metric Lipschitz bound for $V$, **Lemma 3** (Robbins–Siegmund), pointwise **Lemma 4**, and pointwise **Lemma 5** (Fundamental Recursion) |
| `Papers/arxiv_2103_13115/Convergence.lean` | 1,230 | Section V.A/V.B centered error processes $U_k, W_k, \mathtt{e}_k$, conditional moment summability, stochastic **Lemmas 4 & 5**, and **Theorem 1** global almost-sure convergence |
| `Papers/arxiv_2103_13115/ErrataCounterexamples.lean` | 1,465 | Genuine-carrier counterexamples for literal Theorem 1 step-size interval, unweighted Lemma 4 residual, unweighted Eq. (20) combined error norm, and literal Algorithm 1 display vs. Eq. (17) |
| `Papers/arxiv_2103_13115/StochasticBenchmark.lean` | 561 | Nonzero-variance i.i.d. Rademacher mini-batch stochastic game (`bernoulliMeasure`) on `Measure.infinitePi` jointly satisfying Standing Assumptions 1–7 and instantiating **Theorem 1** end-to-end |

## Source-to-Lean Correspondence

| Paper Item (`Fast-main_v8.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2103_13115`) |
|:--- |:--- |
| Composite payoff Eq. (1) & Standing Assumption 1 | `CoupledCompositeGame.totalCost`, `CoupledCompositeGame.IsStandingAssumption1` |
| Standing Assumption 2 | `CoupledCompositeGame.IsStandingAssumption2` |
| Affine coupling Eq. (2) & Standing Assumption 3 | `CoupledCompositeGame.collectiveFeasibleSet`, `CoupledCompositeGame.agentFeasibleSet`, `CoupledCompositeGame.IsStandingAssumption3` |
| Pseudogradient Eq. (5) & Standing Assumption 4 | `CoupledCompositeGame.pseudogradient`, `CoupledCompositeGame.IsStandingAssumption4` |
| GNE Eq. (4), KKT system Eq. (6), v-GNE existence | `CoupledCompositeGame.IsGNE`, `CoupledCompositeGame.IsKKTVariationalPair`, `CoupledCompositeGame.IsVariationalGNE`, `CoupledCompositeGame.IsKKTVariationalPair.isGNE`, `CoupledCompositeGame.exists_isVariationalGNE` |
| Standing Assumption 5 & Laplacians $\mathbf{L}, \bar{\mathbf{L}}$ | `IsStandingAssumption5`, `weightedLaplacian`, `tensorizedLaplacian`, `norm_weightedLaplacian_le_two_mul_maxWeightedDegree`, `weightedLaplacian_eq_zero_iff` |
| Splitting operators $V = V_1 + V_2$ and $T$ | `distributedForwardOp`, `distributedForwardOp1`, `distributedForwardOp2`, `distributedSubdiffOp`, `distributedInclusionOp` |
| **Lemma 1** | `isMaximalMonotone_distributedForwardOp`, `lipschitzWith_distributedForwardOp`, `isMaximalMonotone_distributedSubdiffOp`, `isMaximalMonotone_distributedInclusionOp` |
| **Proposition 1** (zeros of $V + T$ vs. v-GNE) | `mem_zeroSet_distributedInclusionOp_iff_exists_isKKTVariationalPair`, `image_primalProj_zeroSet_distributedInclusionOp`, `nonempty_zeroSet_distributedInclusionOp` |
| Expectation cost Eq. (9), mini-batch Eq. (10), Standing Assumption 6 | `expectedSmoothCost`, `miniBatchGradEstimator`, `miniBatchPseudogradient`, `IsStandingAssumption6` |
| Random forward operator $\hat{V}_k$, error Eq. (12), Standing Assumption 7, **Remark 1** | `stochasticForwardOp`, `stochasticError`, `IsStandingAssumption7`, `isStandingAssumption7_of_iid_miniBatch` |
| **Algorithm 1**, Eq. (17), $\Psi$ Eq. (18), **Remark 2** | `precondOp`, `invPrecondOp`, `warpedResolvent`, `risfbfX`, `risfbfZ`, `risfbfY`, `primalProj_risfbfY`, `primalProj_risfbfX_succ`, `risfbfX_succ_of_sfbf` |
| Residual $r_\Psi(x)$ & zero-set equivalence | `metricResidualPsi`, `metricResidualPsi_eq_zero_iff_mem_zeroSet` |
| **Lemma 2** | `norm_affine_comb_sq`, `metricNorm_affine_comb_sq` |
| **Lemma 3** (Robbins–Siegmund) | `robbins_siegmund` |
| **Lemma 4** | `neg_metricNorm_sub_warpedResolvent_sq_le`, `stochastic_lemma_yzg` |
| **Lemma 5** (Fundamental Recursion) | `fundamental_recursion_anchor`, `fundamental_recursion`, `stochastic_fundamental_recursion` |
| **Theorem 1** | `risfbf_tendsto_zeroSet_rv`, `risfbf_tendsto_isVariationalGNE`, `risfbf_tendsto_isVariationalGNE_const_init`, `risfbf_tendsto_isGNE`, `risfbf_tendsto_isGNE_const_init` |

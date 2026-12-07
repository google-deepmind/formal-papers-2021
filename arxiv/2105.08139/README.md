# Formalization of `arXiv:2105.08139v2`: Optimal Portfolio with Power Utility of Absolute and Relative Wealth

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two formula discrepancies in the compiled text of Andrey Sarantsev, *"Optimal Portfolio with Power Utility of Absolute and Relative Wealth"* (`arXiv:2105.08139v2`, `main.tex`, Sections 2.3 and 3.2–3.3), together with compiling Lean counterexamples under all standing assumptions of the paper, the repaired optimality theorems, and the explicit regularity hypotheses and probability-space realization used in the formalization.

---

### 1. Tradable-Benchmark CAPM Optimal Portfolio — Section 2.3, Theorem 2, Eq. (11)

#### Compiled Source Statement
In `main.tex` (`arXiv:2105.08139v2`), Section 2.3, Theorem 2 (Eq. (11)), for the continuous-time CAPM market with tradable benchmark $S_0$ and $N$ additional risky assets $S_1, \dots, S_N$ under the market-exposure constraint $\pi_0(t) + \mathbf{b}\cdot\pi_{1..N}(t) = \beta_0$ (Eq. (9)), the optimal weights on $S_1, \dots, S_N$ are stated as:
$$\mathbf{q}_{\text{paper}}(t) = \sigma^2 \mathbf{C}^{-1}\bigl(\mathbf{v}(t) - v_0(t)\mathbf{b}\bigr), \qquad \begin{bmatrix} v_0(t) \\ \mathbf{v}(t) \end{bmatrix} = \sum_{j=1}^k \gamma_j \mathbf{A}\rho_j(t).$$

#### Mathematical Analysis and Amended Formula
In Section 3.2 (the unnumbered block-product display between Eqs. (20) and (21)), the block matrix-vector product
$$\mathbf{A}\begin{bmatrix} q_0 \\ \mathbf{q} \end{bmatrix} = \begin{bmatrix} \sigma^2 & \sigma^2\mathbf{b}^\top \\ \sigma^2\mathbf{b} & \mathbf{C} + \sigma^2\mathbf{b}\mathbf{b}^\top \end{bmatrix}\begin{bmatrix} q_0 \\ \mathbf{q} \end{bmatrix} = \sigma^2(q_0 + \mathbf{b}\cdot\mathbf{q})\begin{bmatrix} 1 \\ \mathbf{b} \end{bmatrix} + \begin{bmatrix} 0 \\ \mathbf{C}\mathbf{q} \end{bmatrix}$$
is written with an extraneous factor $\sigma^2$ multiplying $\mathbf{C}\mathbf{q}$, and in solving the Lagrange stationarity system (Eqs. (22)–(23) and the surrounding displays in Section 3.2)
$$(\mu - r)\begin{bmatrix} 1 \\ \mathbf{b} \end{bmatrix} - \begin{bmatrix} v_0(t) \\ \mathbf{v}(t) \end{bmatrix} - \gamma \sigma^2 \beta_0 \begin{bmatrix} 1 \\ \mathbf{b} \end{bmatrix} - \gamma \begin{bmatrix} 0 \\ \mathbf{C}\mathbf{q} \end{bmatrix} + \lambda \begin{bmatrix} 1 \\ \mathbf{b} \end{bmatrix} = \begin{bmatrix} 0 \\ \mathbf{0} \end{bmatrix},$$
the head component gives $\mu - r - \gamma \sigma^2 \beta_0 + \lambda = v_0(t)$, so the tail components satisfy $v_0(t)\mathbf{b} - \gamma \mathbf{C}\mathbf{q} = \mathbf{v}(t)$. Dividing by $-\gamma$ yields the constrained optimum:
$$\mathbf{q}^*(t) = -\frac{1}{\gamma} \mathbf{C}^{-1}\bigl(\mathbf{v}(t) - v_0(t)\mathbf{b}\bigr), \qquad q_0^*(t) = \beta_0 - \mathbf{b}\cdot\mathbf{q}^*(t).$$
Notice that Example 3 in Section 2.3 (where $k = 1$ and $\rho_1 = \theta \mathbf{e}_0$) still gives $\mathbf{q}^*(t) = \mathbf{0}$ and $q_0^*(t) = \beta_0$ because $\mathbf{v}(t) = \gamma_1\theta\sigma^2\mathbf{b} = v_0(t)\mathbf{b}$, so $\mathbf{v}(t) - v_0(t)\mathbf{b} = \mathbf{0}$.

#### Lean Counterexample and Amended Theorem
- **Counterexample**: `Papers.arxiv_2105_08139.thm_capm_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2105_08139/WitnessesAndErrata.lean) constructs a concrete CAPM market (`N = 1, k = 1, r = 0, μ = 1, σ = 1, b = [0], C = [[1]], γ = 1/2, γ₁ = 1, β₀ = 1, ρ₁ = (0, 1), T = 1`) satisfying every standing assumption (`r < μ`, `σ > 0`, `β₀ > 0`, `γ ∈ (0, 1)`, `C.PosDef`, `T > 0`) together with a positive (economically meaningful) benchmark weight `γ₁ > 0`, where both $\pi_{\text{paper}} = (1, 1)$ and $\pi^* = (1, -2)$ satisfy $\beta = 1$, and
  $$\mathbb{E}[\mathcal{U}(\pi_{\text{paper}})] = e^{3/4} < e^{15/8} = \mathbb{E}[\mathcal{U}(\pi^*)].$$
- **Formalized statement**: `Papers.arxiv_2105_08139.optimalCapmPortfolio_is_optimal` in [CapmTradable.lean](Papers/arxiv_2105_08139/CapmTradable.lean) (along with Example 3 in `Papers.arxiv_2105_08139.optimalCapmPortfolio_single_mixed_benchmark`).

---

### 2. Non-Tradable-Benchmark CAPM Optimal Portfolio — Section 2.3, Theorem 3, Eq. (13)

#### Compiled Source Statement
In `main.tex` (`arXiv:2105.08139v2`), Section 2.3, Theorem 3 (Eq. (13)), when direct investment in $S_0$ is unavailable and portfolios $\pi = (\pi_1, \dots, \pi_N)$ satisfy $\mathbf{b}\cdot\pi(t) = \beta_0$, the optimal portfolio is stated as the benchmark-independent vector:
$$\pi_{\text{paper}}(t) = \frac{\beta_0 \mathbf{C}^{-1}\mathbf{b}}{\mathbf{b}^\top \mathbf{C}^{-1}\mathbf{b}}.$$

#### Mathematical Analysis and Amended Formula
In Section 3.3, the unnumbered display immediately following Eq. (25) accurately solves the Lagrange multiplier system to obtain:
$$\mathbf{p}^*(t) = -\frac{1}{\gamma}\mathbf{w}(t) + \frac{\beta_0 + \frac{1}{\gamma}\bigl(\mathbf{w}(t)\cdot\mathbf{b}\bigr)}{\mathbf{b}^\top \mathbf{C}^{-1}\mathbf{b}}\mathbf{C}^{-1}\mathbf{b}, \qquad \mathbf{w}(t) = \sum_{j=1}^k \gamma_j \rho_j(t).$$
However, the sentence immediately following that display concludes that the benchmark terms $-\frac{\gamma_j}{\gamma}\rho_j(t)$ cancel out to give Eq. (13). In general, those terms do not cancel: that display coincides with $\pi_{\text{paper}}(t)$ if and only if $\mathbf{w}(t)$ is proportional to $\mathbf{C}^{-1}\mathbf{b}$ (proved as `optimalCapmNoBenchPortfolio_eq_claimed_iff` in [CapmNonTradable.lean](Papers/arxiv_2105_08139/CapmNonTradable.lean)). That proportionality holds in the benchmark-free case $\gamma_1 = \dots = \gamma_k = 0$ (`optimalCapmNoBenchPortfolio_zero_bench`) or when $\mathbf{w}(t)$ is parallel to $\mathbf{C}^{-1}\mathbf{b}$, but fails for general benchmark portfolios $\rho_j$.

#### Lean Counterexample and Amended Theorem
- **Counterexample**: `Papers.arxiv_2105_08139.thm_capm_new_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2105_08139/WitnessesAndErrata.lean) constructs a concrete non-tradable-benchmark CAPM market (`N = 2, k = 1, r = 0, μ = 1, σ = 1, b = (1, 0), C = I₂, γ = 1/2, γ₁ = 1, β₀ = 1, ρ₁ = (0, 1), T = 1`) satisfying every standing assumption (`b ≠ 0`, `r < μ`, `σ > 0`, `β₀ > 0`, `γ ∈ (0, 1)`, `C.PosDef`, `T > 0`) together with a positive (economically meaningful) benchmark weight `γ₁ > 0`, where both $\pi_{\text{paper}} = (1, 0)$ and $\pi^* = (1, -2)$ satisfy $\mathbf{b}\cdot\pi = 1$, and
  $$\mathbb{E}[\mathcal{U}(\pi_{\text{paper}})] = e^{5/4} < e^{7/4} = \mathbb{E}[\mathcal{U}(\pi^*)].$$
- **Formalized statement**: `Papers.arxiv_2105_08139.optimalCapmNoBenchPortfolio_is_optimal` in [CapmNonTradable.lean](Papers/arxiv_2105_08139/CapmNonTradable.lean).

---

### 3. Benchmark Regularity, Filtered Probability Space, and Explicit Side Conditions

- **Deterministic bounded measurable benchmark portfolios**: In `main.tex`, Assumption 2 states boundedness of $\mathbf{g}, r, \mathbf{A}$ without explicitly restricting the benchmark portfolios $\rho_1, \dots, \rho_k$, while Section 2.1 writes $\rho_j(t)$ as a function of time alone and Section 3.1 assumes without loss of generality that $\rho_1, \dots, \rho_k$ (together with $r, \mathbf{g}, \mathbf{A}$) are constant in time. In this formalization, benchmark portfolios $\rho_1, \dots, \rho_k$ are restricted to deterministic bounded measurable functions of time (`IsDeterministicBoundedPortfolio` in [WealthProcess.lean](Papers/arxiv_2105_08139/WealthProcess.lean)). This regularity condition is mathematically necessary: if $\rho_j$ were unbounded, $\pi^*$ would fail to be a bounded portfolio; and if $\rho_j$ were allowed to be stochastic (adapted and bounded), Theorem 1 would fail due to intertemporal hedging (since $\int_0^T H(s, \pi^*(s))\,\mathrm{d}s$ would become random and could no longer be factored deterministically out of $\mathbb{E}^*[\cdot]$; e.g., for $N=M=k=1, T=2, r=0, g=0, A=1, \gamma=1/2, \gamma_1=1$ with $\rho_1(t, \omega) = \mathbf{1}_{(1,2]}(t)\mathbf{1}_{\{W_1(1, \omega) > 0\}}$, tilting slightly away from $\pi^*$ on $[0, 1]$ can hedge the regime switch at $t = 1$ and strictly outperform $\pi^*$).
- **Arbitrary filtered Brownian probability space and admissible portfolios**: All main definitions, SDEs, Girsanov representations, and optimality theorems hold on an arbitrary filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ carrying an $M$-dimensional independent continuous filtered Brownian motion $\mathbf{W}$ (`IsFilteredIndepPreBrownian` together with almost-sure sample-path continuity, without specialization to canonical Wiener space). Admissible portfolios $\pi$ are formalized as bounded strongly predictable processes (`IsBoundedPortfolio`, which includes every bounded adapted left-continuous or continuous portfolio via `isPortfolio_of_isLeftContinuous`). The unconditional non-vacuity witnesses and compiled-paper counterexamples existentially instantiate $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P}, \mathbf{W})$ via `piGluedWienerProcess` and `piGluedWienerMeasure`, while the `*_on` variants establish the same concrete markets on any given filtered Brownian space.
- **Explicit non-degeneracy hypotheses**: Where the paper leaves non-degeneracy implicit in matrix inversion or constraint feasibility, the Lean theorems state the corresponding hypotheses explicitly: positive definiteness of the residual covariance matrix (`C.PosDef`), non-zero benchmark volatility (`σ ≠ 0`) in the tradable-benchmark CAPM market ([CapmTradable.lean](Papers/arxiv_2105_08139/CapmTradable.lean)), and a non-zero beta vector (`b ≠ 0`) in the non-tradable-benchmark CAPM market ([CapmNonTradable.lean](Papers/arxiv_2105_08139/CapmNonTradable.lean)).

## Source & Attribution

- **Title**: *Optimal Portfolio with Power Utility of Absolute and Relative Wealth*
- **Author(s)**: Andrey Sarantsev
- **Copyright**: Copyright © 2021 Andrey Sarantsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08139 (`arXiv:2105.08139v2`); arXiv q-fin.PM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This Lean 4 formalization covers the entire compiled document of `arXiv:2105.08139v2` (`main.tex`, Sections 1.1, 2.1–2.3, and 3.1–3.3 up to `\end{document}`; trailing draft material after `\end{document}` in the raw source file is not part of the compiled paper).

All definitions, stochastic differential equations, Girsanov measure transformations, optimality theorems, specialization examples, non-vacuity witnesses, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s and zero extra axioms.

Two compiled-paper formula discrepancies in Theorems 2 and 3 (Eqs. (11) and (13)) are amended in the main CAPM optimality theorems and accompanied by compiling counterexamples under every standing assumption of the paper; see `## Formalization Notes`.

---

## Section-to-Module Correspondence

| Compiled Source Section (`arXiv:2105.08139v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1, Eq. (1) & CRRA identity | [MarketModel.lean](Papers/arxiv_2105_08139/MarketModel.lean) | `powerUtility`, `powerUtility_zero`, `powerUtility_of_ne_zero`, `crra_powerUtility` |
| Sec. 2.1–2.2, symmetric $\mathbf{A}^{1/2}$ & Assumptions 2–3 | [MarketModel.lean](Papers/arxiv_2105_08139/MarketModel.lean) | `covSqrt`, `covSqrt_mul_transpose_self`, `measurable_covSqrt_comp`, `posDef_of_uniformElliptic`, `dotProduct_self_inv_mulVec_le`, `exists_pos_mulVec_le_of_posDef`, `ContinuousMarket`, `ContinuousMarket.cov`, `ContinuousMarket.ofCov` |
| Sec. 2.1 & Sec. 3.1, Eqs. (14)–(15) & unnumbered bond/asset/wealth SDEs | [WealthProcess.lean](Papers/arxiv_2105_08139/WealthProcess.lean) | `IsPortfolio`, `IsBoundedPortfolio`, `IsDeterministicBoundedPortfolio`, `bondProcess`, `assetProcess`, `wealthLogProcess`, `wealthProcess`, `IsAssetProcess`, `IsWealthProcess`, `isMultiLocalItoProcess_bondProcess`, `isMultiLocalItoProcess_wealthLogProcess`, `isWealthProcess_wealthProcess`, `isMultiLocalItoProcess_log_of_isWealthProcess`, `isWealthProcess_unique`, `isAssetProcess_assetProcess`, `isAssetProcess_unique` |
| Sec. 2.2 Eq. (4) & Sec. 3.1 Eqs. (17)–(18) (and preceding $F, G$ displays), Hamiltonian $H = F + G/2$ | [Hamiltonian.lean](Papers/arxiv_2105_08139/Hamiltonian.lean) | `quadDriftSlice`, `quadDiffVecSlice`, `quadDiffSlice`, `quadHamiltonianSlice`, `quadHamiltonianSlice_sub_eq`, `quadHamiltonianSlice_sub_of_linear_orth`, `quadHamiltonianSlice_le_of_posDef`, `quadHamiltonianSlice_lt_of_posDef`, `terminalHamiltonian`, `optimalTerminalPortfolio`, `isDeterministicBoundedPortfolio_optimalTerminalPortfolio`, `optimalTerminalPortfolio_orth`, `terminalHamiltonian_le_optimal`, `terminalHamiltonian_lt_optimal` |
| Sec. 2.2 Eq. (3) (and relative-wealth rewrite) & Sec. 3.1 Eq. (16) | [TerminalUtility.lean](Papers/arxiv_2105_08139/TerminalUtility.lean) | `terminalUtility`, `expectedTerminalUtility`, `terminalUtility_eq_relative`, `terminalUtility_eq_exp`, `weightedLogWealth`, `girsanovWeight`, `isMultiLocalItoProcess_weightedLog`, `terminalUtility_eq_exp_integral_mul_stochasticExp` |
| Sec. 3.1, Girsanov measure & comparison (unnumbered displays between Eqs. (16) and (17)) | [GirsanovComparison.lean](Papers/arxiv_2105_08139/GirsanovComparison.lean) | `expectedTerminalUtility_eq_girsanov`, `expectedTerminalUtility_det_eq_exp`, `expectedTerminalUtility_const_eq_exp`, `expectedTerminalUtility_le_of_pointwise_le`, `expectedTerminalUtility_lt_of_pointwise_lt` |
| Sec. 2.2, Theorem 1 (Eq. (4)), Examples 1–2 | [TerminalOptimization.lean](Papers/arxiv_2105_08139/TerminalOptimization.lean) | `optimalTerminalPortfolio_is_optimal`, `expectedTerminalUtility_const_lt_optimal`, `optimalTerminalPortfolioOfCov`, `optimalTerminalPortfolio_ofCov_is_optimal`, `optimalTerminalPortfolio_single_asset_benchmark`, `optimalTerminalPortfolio_mixed_benchmark`, `exists_terminalOptimization_witness_on`, `exists_terminalOptimization_witness` |
| Sec. 2.3 & 3.2, CAPM with tradable benchmark, Eqs. (5)–(11) & (19)–(23), Theorem 2, Example 3 | [CapmTradable.lean](Papers/arxiv_2105_08139/CapmTradable.lean) | `capmDrift`, `capmCovMatrix`, `capmVolMatrix`, `capmMarket`, `HasPortfolioBeta`, `capmBenchCovHead`, `capmBenchCovTail`, `optimalCapmPortfolio`, `optimalCapmPortfolio_orth`, `optimalCapmPortfolio_is_optimal`, `expectedTerminalUtility_capm_const_lt_optimal`, `optimalCapmPortfolio_single_mixed_benchmark` |
| Sec. 2.3 & 3.3, CAPM without direct benchmark, Eqs. (12)–(13) & (24)–(25), Theorem 3 | [CapmNonTradable.lean](Papers/arxiv_2105_08139/CapmNonTradable.lean) | `capmNoBenchDrift`, `capmNoBenchCovMatrix`, `capmNoBenchVolMatrix`, `capmNoBenchMarket`, `expectedTerminalUtility_capm_cons_zero`, `weightedBenchPortfolio`, `optimalCapmNoBenchPortfolio`, `optimalCapmNoBenchPortfolio_is_optimal`, `expectedTerminalUtility_capmNoBench_const_lt_optimal`, `optimalCapmNoBenchPortfolio_zero_bench`, `optimalCapmNoBenchPortfolio_eq_claimed_iff` |
| Intended-domain witnesses & compiled-paper counterexamples | [WitnessesAndErrata.lean](Papers/arxiv_2105_08139/WitnessesAndErrata.lean) | `exists_capmOptimization_witness_on`, `exists_capmOptimization_witness`, `exists_capmNoBenchOptimization_witness_on`, `exists_capmNoBenchOptimization_witness`, `thm_capm_counterexample_on`, `thm_capm_counterexample`, `thm_capm_new_counterexample_on`, `thm_capm_new_counterexample` |

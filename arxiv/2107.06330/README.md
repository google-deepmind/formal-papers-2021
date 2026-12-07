# Multi-Variance Replica Exchange Stochastic Gradient MCMC for Inverse and Forward Bayesian PINNs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Guang Lin, Yating Wang, and Zecheng Zhang, *"Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian physics-informed neural network"*, `arXiv:2107.06330v1` (`main26.tex`).

## Source & Attribution

- **Title**: *Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian physics-informed neural network*
- **Author(s)**: Guang Lin, Yating Wang, Zecheng Zhang
- **Copyright**: Copyright © 2021 Guang Lin, Yating Wang, Zecheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06330v1 (`arXiv:2107.06330v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations, proofs, counterexamples, and refutations in `Papers.arxiv_2107_06330` are verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external literature axioms.

**Scope notice:**
- **Section 4, Theorem 4.2 (`main26.tex:382-390`) is irreparably false** and is formally refuted under standard Lean axioms (`Papers.arxiv_2107_06330.disproof_theorem2_discretization`), backed by a full `Ω(√η)` `L²(sup)` discretization lower bound (`Papers.arxiv_2107_06330.sqrt_lower_bound_discretization`) and a joint standing-hypothesis non-vacuity theorem (`Papers.arxiv_2107_06330.theorem2_hypotheses_nonvacuous`).
- **Repaired local discrepancies** in eq. (7), Theorem 4.1 / eq. (14), eqs. (16)–(17), and Experiment 1 are documented with counterexamples and sharp repaired proofs in [Formalization Notes](#formalization-notes).
- **Section 5 empirical outputs**: Analytical PDE models, boundary/initial conditions, two-sensor vs. one-sensor inverse solution sets, and inverse identifiability theorems are formalized in `Applications.lean`. Neural-network architectures, stochastic training runs, runtime benchmarks, scatter plots (`graphs/*.png`), and Tables 1–5 are empirical computational experiments rather than theorem claims.

## Module Map

| Module | Coverage (`main26.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv-2107.06330.lean` | Full paper | Top-level umbrella exporting all 17 leaf modules |
| `Defs.lean` | §2–§4.1 | `tempGap`, `swapRate`, `clippedSwapRate`, `gibbsDensity`, `reLDInvariantDensity`, `sgldStep`, `miniBatchEnergy`, `multiVarSwapEst`, `literalMultiVarSwapEst`, `twoChainDiffMatrix`, `IsAlphaSmooth`, `IsDissipativeEnergy` |
| `Preliminaries.lean` | §2–§3 (`138–263`) | `langevinFokkerPlanck_gibbsDensity_eq_zero`, `twoChainFokkerPlanck_reLDInvariantDensity_eq_zero`, `reLDInvariantDensity_mul_clippedSwapRate_comm`, `reLDInvariantDensity_swap_asymm`, `avg_miniBatchEnergy_eq_bayesianEnergy`, `literalMiniBatchEnergy_biased_counterexample`, `integral_reSGLDSwapEst_eq_swapRate`, `neg_log_bayesPosteriorUnnorm_gaussian` |
| `SwappingEstimator.lean` | §4 Thm 4.1 (`289–335`) | `integral_multiVarSwapEst_eq_swapRate`, `martingale_multiVarSwapProcess`, `multiVarSwapProcess_ito_sde`, `integral_multiVarSwapEst_eq_via_martingale`, `literalMultiVarSwapEst_biased_counterexample`, `integral_corrMultiVarSwapEst_eq`, `indep_weight_variance_optimal`, `indep_weight_variance_eq_iff` |
| `Applications.lean` | §5 (`437–766`) | `exp1_init_erratum`, `exp1Sol_pde_identity`, `exp1_two_sensor_iff`, `exp1_two_sensor_ncard`, `exp1_one_sensor_eq_sphere`, `exp1_one_sensor_infinite`, `qgd_pde_identity`, `qgd_alpha_identifiable`, `nonlin_pde_identity`, `nonlin_alpha_identifiable` |
| `ReLDSpace.lean` | §4.1 (`337–381`) | Coupled Brownian–Poisson–mark space `ReLDSpace`, filtrations `reLDFiltration`, `reLDGridFiltration`, independence laws, and `harmonicEnergy` |
| `ContinuousSwitching.lean` | §4.1 (`337–354`) | Constructive `contSwitchState`, predictable `contDiffColPred`, global $L^2$ solution `contSwitchingBeta` (`isLinearItoSDESolution_contSwitchingBeta`, `isVectorMultiItoProcess_contSwitchingBeta`) |
| `DiscreteSwitching.lean` | §4.1 eq. (16) | Causal Poisson count `causalCount`, residual threshold `discResRatio`, coupled discrete Euler iterates `discGridBeta` and `discGridState` |
| `SemiDiscreteSwitching.lean` | §4.1 eq. (16)–(17) | Continuous-time interpolation `discSwitchingBeta`, `isVectorMultiItoProcess_discSwitchingBeta`, and constant-state coordinate expansion `discGridBeta_coord_constState` |
| `DiscreteTransition.lean` | §4.1 eq. (16) | Exact conditional transition rate `condExp_discGridState_flip_ae_eq` matching $r \min(1, S) \eta$ |
| `ContinuousIBP.lean` | §4.1 (`337–354`) | Integration-by-parts primitive `ibpPrim` vs Itô integral (`ae_ibpPrim_eq_itoIntegral`) and pathwise OU identification (`contSwitchingBeta_eq_ouPath_ae_on_noThirdJump`) |
| `IbpMoments.lean` | §4.1 (`337–354`) | Centered $L^2$ moments of `ibpPrim` increments and exact coordinate OU recursions on the first two switching intervals |
| `ShiftFiltration.lean` | §4.1 (`337–354`) | Full-clock filtration `reLDFullClockFiltration`, post-$s$ Brownian shift $\sigma$-algebra `reLDShiftSigma`, and independence (`indep_reLDShiftSigma_reLDFullClock`) |
| `GaussianLaws.lean` | §4.1 (`337–390`) | Characteristic-function identification `hasLaw_exp_neg_ibpPrim_sub_gaussianReal` and quantitative `gaussianReal` / `expMeasure` interval bounds |
| `DiscretizationCloseness.lean` | §4.1 (`337–390`) | $O(\eta^2)$ second-moment closeness `integral_sq_contExpInc_sub_discExpSum_le` and `integral_sq_ouZero_sub_discConstBeta₀_le` |
| `DiscretizationEvents.lean` | §4.1 (`337–390`) | Localization events `eInitSet`, `eIncSet`, swapping-rate gap `sDiscVal_lt_sContVal_on_event`, and disjoint `disagreeEvent` probability lower bound `disagreeEvent_prob_ge` |
| `DiscretizationMoments.lean` | §4.1 (`337–390`) | Pre-/post-jump decomposition `preDiffVal + postDiffVal`, uniform variance bound `integral_sq_postDiffVal_ge`, and event-restricted $L^2$ bound `setIntegral_sq_disagreeEvent_ge` |
| `DiscretizationLowerBound.lean` | §4.1 Thm 4.2 (`382–390`) | `sqrt_lower_bound_discretization`, `theorem2_hypotheses_nonvacuous`, and refutation `disproof_theorem2_discretization` |

## Formalization Notes

Documented statement discrepancies in Guang Lin, Yating Wang, Zecheng Zhang, *"Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian physics-informed neural network"*, `arXiv:2107.06330v1` (`main26.tex`). All counterexamples and disproofs below are formally proved in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

---

### 1. Theorem 4.2 (`main26.tex:382-390`) — Discretization Error Rate is $\Theta(\sqrt{\eta})$, not $O(\eta)$

- **Compiled claim (`main26.tex:382-390`)**: Under $\alpha$-smoothness (Eq. (18), `main26.tex:373`), $(a, b)$-dissipativity (Eq. (19), `main26.tex:377`), and step size $0 < \eta < \min(1, a / \alpha^2)$ (written $1 \cap \frac{a}{\alpha^2}$ at line 383), Theorem 4.2 asserts the existence of constants $C_1, C_2, C_3$ (stated at line 390 to depend on $\tau_1, \tau_2, d, T, \alpha, a, b$ and $r$, independently of $\eta$) such that
  $$\mathbb{E}\Big[\sup_{0 \le t \le T} \|\beta_t - \beta_t^{\eta}\|^2\Big] \le C_1 \eta + C_2 \max_k \mathbb{E}[\|\Phi^2_k\|^2] + C_3 \max_k \sqrt{\mathbb{E}[|\Phi^1_k|^2]}.$$
- **Mathematical discrepancy**: Even with exact gradients ($\Phi^2_k = 0$), exact swapping rate ($\Phi^1_k = 0$), and smooth dissipative quadratic potential $U(x) = \frac{1}{2}\|x\|^2$, the continuous replica-exchange switching SDE (Eq. (15), `main26.tex:341-354`) jumps instantaneously between diffusion matrices $M_0$ and $M_1$ at inhomogeneous Poisson arrival times with intensity $r \min(1, S(\beta^1_t, \beta^2_t))$, whereas the semi-discrete Euler interpolation (Eqs. (16)–(17), `main26.tex:358-370`) updates its discrete switching state only at grid endpoints $k\eta$. When $U(\beta^1_t) < U(\beta^2_t)$ triggers a jump in the continuous process at the beginning of a grid step without a matching discrete flip (or vice versa), state disagreement occurs with probability $\Omega(\eta \sqrt{\eta})$ per grid step across $\Omega(\eta^{-1})$ steps on $[0, 1]$, contributing $\Omega(\eta)$ variance per disagreement interval and producing an irreducible $\Omega(\sqrt{\eta})$ $L^2(\sup)$ error floor.
- **Formal Lean disproof & non-vacuity witness (`DiscretizationLowerBound.lean`)**:
  - `Papers.arxiv_2107_06330.disproof_theorem2_discretization`: Proves under standard Lean axioms that no constants $C_1, C_2, C_3 : \mathbb{R}$ (even allowed to depend arbitrarily on all fixed parameters) can satisfy the claimed $O(\eta)$ inequality for the canonical coupled harmonic system (`U = harmonicEnergy 1`, $d = 1, \tau_1 = 1, \tau_2 = 4, r = 1, T = 1, \alpha = 1, a = 1, b = 0, \beta_0 = 0, \Phi^1 = 0, \Phi^2 = 0$) across valid step sizes $0 < \eta < \min(1, a / \alpha^2)$.
  - `Papers.arxiv_2107_06330.theorem2_hypotheses_nonvacuous`: Verifies jointly that all standing and local hypotheses of Theorem 4.2 (including $C^\infty$ smoothness, $\alpha$-smoothness, dissipativity, Brownian filtration laws, Itô SDE membership for both `contSwitchingBeta` and `discSwitchingBeta`, discrete Euler step equations, and exact conditional switching probability `r * clippedSwapRate ... * η`) hold on `ReLDSpace 1` for every step size $\eta = N^{-1}$ ($N \ge 10^{20}$).
  - `Papers.arxiv_2107_06330.sqrt_lower_bound_discretization`: Establishes the quantitative lower bound $c_{\mathrm{sqrt}} \sqrt{\eta} \le \mathbb{E}[\sup_{0 \le t \le 1} \|\beta_t - \beta_t^{\eta}\|^2]$ for $\eta = N^{-1}$ ($N \ge 10^{20}$).
- **Downstream impact**: Section 5 numerical PDE examples do not depend on Theorem 4.2 and are formalized independently in `Applications.lean`.

---

### Repaired Discrepancies

### 2. Eq. (7) Mini-Batch Energy Summation Upper Bound (`main26.tex:209`)

- **Compiled claim (Eq. (7), `main26.tex:209`)**: Writes $\hat{U}(\beta) = -\log(p(\beta)) - \frac{N}{n} \sum_{i=1}^N \log(p(d_{s_i} \mid \beta))$ where $\{s_i\}_{i=1}^n$ is a mini-batch of size $n$.
- **Discrepancy & repair**: The summation upper limit should be $n$ rather than $N$. For $N = 2$ and $n = 1$, summing over `Fin N` gives uniform average $4$ rather than the true energy $2$ (`Papers.arxiv_2107_06330.literalMiniBatchEnergy_biased_counterexample` in `Preliminaries.lean`). Summing over `Fin n` (`Papers.arxiv_2107_06330.miniBatchEnergy` in `Defs.lean`) restores exact unbiasedness (`Papers.arxiv_2107_06330.avg_miniBatchEnergy_eq_bayesianEnergy` in `Preliminaries.lean`).

### 3. ReSGLD Swap Update Index Typo & Unclipped Detailed Balance (`main26.tex:175, 230, 233`)

- **Compiled claim (`main26.tex:230`)**: Writes the chain swap update as $(b_k^{re, 1}, b_k^{re, 2}) = (b_{k+1}^{re, 2}, b_{k+1}^{re, 2})$, duplicating component $2$ on the right-hand side instead of exchanging components as $(b_{k+1}^{re, 2}, b_{k+1}^{re, 1})$ (also sharing the symbol $\varepsilon_k$ across lines 225–227).
- **Unclipped swap rate (`main26.tex:175, 233`)**: Defines $S(\beta^1, \beta^2) = \exp(\tau_\delta (U(\beta^1) - U(\beta^2)))$, which can exceed $1$ when $U(\beta^1) > U(\beta^2)$ and $\tau_1 < \tau_2$. Detailed balance fails for the unclipped rate whenever $0 < \tau_1 < \tau_2$ and $U(\beta_1) \neq U(\beta_2)$ (`Papers.arxiv_2107_06330.reLDInvariantDensity_swap_asymm` in `Preliminaries.lean`), whereas the clipped Metropolis rate `clippedSwapRate` (`min 1 (swapRate ...)`) satisfies exact detailed balance (`Papers.arxiv_2107_06330.reLDInvariantDensity_mul_clippedSwapRate_comm`).

### 4. Theorem 4.1 / Eq. (14) Sign Discrepancy and Unused Parameters (`main26.tex:290, 294` vs `312–313`)

- **Compiled claim (Eq. (14), `main26.tex:294`)**: States unbiasedness of
  $$\hat{S} = \exp\Big(\tau_\delta\big(a_1(\hat{U}_1(\beta^1) - \hat{U}_1(\beta^2)) - a_2(\hat{U}_2(\beta^1) - \hat{U}_2(\beta^2)) - (a_1\sigma_1 + a_2\sigma_2)^2 \tau_\delta\big)\Big).$$
- **Discrepancy & repair**: The minus sign `- a_2 (...)` in eq. (14) (`main26.tex:294`) conflicts with `+ a_2 (...)` used in the paper's proof (`main26.tex:312-313`). Under all Theorem 4.1 assumptions ($a_1, a_2 > 0$, $a_1 + a_2 = 1$, $0 < \tau_1 < \tau_2$, $\sigma_1, \sigma_2 > 0$, and the common-noise Gaussian error structure at `main26.tex:304-307`), the literal formula (`Papers.arxiv_2107_06330.literalMultiVarSwapEst`) is strictly biased downward (`Papers.arxiv_2107_06330.integral_literalMultiVarSwapEst_eq`, `literalMultiVarSwapEst_lt_swapRate_zero`, `literalMultiVarSwapEst_biased_counterexample`, and `literalMultiVarSwapEst_biased_witness` in `SwappingEstimator.lean`). Replacing `- a_2` with `+ a_2` (`Papers.arxiv_2107_06330.multiVarSwapEst`) yields exact unbiasedness via both Gaussian MGF integration (`integral_multiVarSwapEst_eq_swapRate`) and Itô/martingale calculus (`martingale_multiVarSwapProcess`, `integral_multiVarSwapEst_eq_via_martingale`), and extends to general noise correlation $\rho \in [-1, 1]$ (`integral_corrMultiVarSwapEst_eq`).
- **Minor notation note (`main26.tex:290`)**: Theorem 4.1 sets $b_i = a_i^2$ for $i = 1, 2$, which is unused in eq. (14) and its proof.

### 5. Eqs. (16)–(17) & Theorem 4.2 Notational Discrepancies (`main26.tex:354, 358, 362–363, 383, 420–429`)

- **Eq. (16) (`main26.tex:358`)**: Includes a redundant differential factor $dt$ in $-\eta \nabla \hat{G}_1(\beta^\eta(k))\,dt$ inside the discrete Euler step, and fixes the gradient to $\nabla \hat{G}_1$ rather than the current switching regime gradient $\nabla \hat{G}$ (though for identical energy $U$ in both components $\nabla G$ is unchanged). At line 363, $\hat{G}_2 = [\hat{U}_1(\beta^{\eta, 2}(k)); \hat{U}_2(\beta^{\eta, 1}(k))]$ swaps states instead of temperatures.
- **Unclipped Bernoulli transition probabilities (`main26.tex:354, 363`)**: Writes $r S(\beta_t^1, \beta_t^2)\,dt$ and $r \hat{S}(\beta^{\eta,1}(k), \beta^{\eta,2}(k))\,\eta$ without $[0, 1]$ clipping (`clippedSwapRate`). In `DiscreteSwitching.lean` and `DiscreteTransition.lean`, the constructive discrete flip event `discStepFlip` realizes the well-posed probability `r * clippedSwapRate ... * η` (`condExp_discGridState_flip_ae_eq`).
- **Step-size notation (`main26.tex:383`)**: Writes $0 < \eta < 1 \cap \frac{a}{\alpha^2}$ in place of $0 < \eta < \min(1, \frac{a}{\alpha^2})$, and line 390 omits $\tau_1, \tau_2$ from the parameter list for $C_3$. Both `theorem2_hypotheses_nonvacuous` and `disproof_theorem2_discretization` incorporate $\eta < \min(1, a / \alpha^2)$ explicitly.
- **Proof notation (`main26.tex:420–429`)**: Writes $\Sigma^\eta_{k\eta}$ and $\nabla G(\beta^\eta_{k\eta})$ in the semi-discrete auxiliary equation while mixing $k\eta$ and $[s/\eta]\eta$.

### 6. Section 5 Numerical PDE Benchmarks: Initial Condition Normalization & Editorial Notes (`main26.tex:445, 453, 562, 686, 701`)

- **Experiment 1 initial condition (`main26.tex:445` vs `453`)**: Line 445 states $u(x, 0) = e^{-\|x - x_0\|^2 / \alpha}$, omitting the amplitude factor $\beta = M / (2 \pi h^2)$ included in the exact forward solution $u(x, t) = \beta e^{-(x - x_0)^2 / \alpha} e^{-t}$ at line 453 (which also omits norm bars around $x - x_0 \in \mathbb{R}^2$). At $h = 0.1, M = 1, x = x_0, t = 0$, the forward formula evaluates to $50 / \pi \neq 1$ (`Papers.arxiv_2107_06330.exp1_init_erratum` in `Applications.lean`).
- **Section numbering and minor text (`main26.tex:686, 701, 752`)**: Subsection 5.5 is titled `"Experiment 2 (Nonlinear Inverse)"` after Subsections 5.3 (`Experiment 3`) and 5.4 (`Experiment 4`); line 701 writes `[0, 1]` for the spatial collocation range despite $\Omega = [-1, +1]$ at line 689; line 436 writes `"partial diffusion equations"`, line 687 writes `"as fellow"`, and Table 5 (`main26.tex:752`) mentions `"inversion QGD"`.

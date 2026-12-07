# Wong--Zakai Approximations with Convergence Rate for Regime-Switching SDEs (`arXiv:2101.03250v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with convergence rate for stochastic differential equations with regime switching*, `arXiv:2101.03250v2` (`On_Wong_Zakai_approximations_for_MMSDE.tex`).

## Source & Attribution

- **Title**: *Wong--Zakai approximations with convergence rate for stochastic differential equations with regime switching*
- **Author(s)**: Giang T. Nguyen, Oscar Peralta
- **Copyright**: Copyright © 2021 Giang T. Nguyen, Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03250 (`arXiv:2101.03250v2`, submitted 2021-01-08); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, and counterexample in `Papers.arxiv_2101_03250` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra `axiom` or `megatheorem` declarations.
- **Coverage**: All formalizable definitions, standing assumptions (Assumptions 1--4), lemmas, propositions, theorems, remarks, and Appendix results from Sections 1--7 of `arXiv:2101.03250v2` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`IsCadlag`, `IsItoProcess`, `IsFilteredPreBrownianReal`, `StieltjesFunction`, `BoundedVariationOn`, `poissonMeasure`, `IsStochasticallyDominated`, `Real.lambertW`, `HasPathwiseQuadVarAlong`, `unitPoissonProcess`, `gronwallBound`).
- **Formalization Notes**: Five statement discrepancies identified in `arXiv:2101.03250v2` are documented with compiling genuine-carrier counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2101_03250/ErrataCounterexamples.lean).

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (Preliminaries and notation) | [`Regularity.lean`](Papers/arxiv_2101_03250/Regularity.lean) | `partial1Within`, `partial1`, `partial2`, `partial22`, `IsC00HalfPlane`, `IsC11HalfPlane`, `IsC12HalfPlane`, `halfPlaneReflect`, `HasLinearGrowth`, `IsLocallyLipschitzHalfPlane`, `IsSecondEntryLipschitz` |
| Section 2 (Assumption 1), Section 3.1 (Assumption 2), Section 4 (Proposition 4.1) | [`Assumptions.lean`](Papers/arxiv_2101_03250/Assumptions.lean) | `HasSigmaBounds`, `HasSigmaTimeDerivBound`, `RegimeSDEAssump1`, `RegimeSDEAssump2`, `regimeSDEAssump1_const`, `regimeSDEAssump2_const`, `regimeSDEAssump2_expTime` |
| Sections 2--4 (Eq. (2.2), Section 4.1 Eq. (4.7)) | [`JumpPaths.lean`](Papers/arxiv_2101_03250/JumpPaths.lean) | `IsCadlagJumpPath`, `isCadlagJumpPath_iff_isCadlag`, `jumpLeftLimit`, `jumpTimesFinset`, `jumpCount`, `jumpEpoch`, `supNormOn`, `isStoppingTime_jumpEpochTrunc` |
| Section 2 (Remark 2.4, Eq. (2.4)) & Sections 1, 4 (Eqs. (1.2), (4.1)) | [`StieltjesIntegral.lean`](Papers/arxiv_2101_03250/StieltjesIntegral.lean) | `riemannStieltjesBVIntegral`, `tendsto_riemannStieltjesBVIntegral_of_continuousOn`, `abs_riemannStieltjesBVIntegral_le_of_lipschitzOn`, `riemannStieltjesBVIntegral_eq_integral_mul_of_hasDerivWithinAt`, `riemannStieltjesBVIntegral_chain_integral_add` |
| Section 2, Theorem 2.1 & Remark 2.2 | [`SpacetimeIto.lean`](Papers/arxiv_2101_03250/SpacetimeIto.lean) | `tendsto_spacetime_ito_isC12`, `tendsto_spacetime_bv_isC12`, `isFilteredPreBrownianReal_ito_formula_isC12`, `isItoProcess_ito_formula_isC12`, `isItoProcess_comp_isC12` |
| Section 2, Theorem 2.3 & Remark 2.4 (Eqs. (2.1)--(2.4)) | [`RegimeSwitchingIto.lean`](Papers/arxiv_2101_03250/RegimeSwitchingIto.lean) | `regimeSwitching_telescoping`, `regimeSwitching_ito_formula_of_hasDerivAt`, `regimeSwitching_ito_bv_pathwise`, `regimeSwitching_ito_bv_stieltjes`, `regimeSwitching_ito_formula`, `regimeSwitching_stratonovich_limit` |
| Section 3.1 (Lemma 3.3), Section 4.1 (Assumption 3, Lemma 4.2), Appendix Section 7.1 (Lemma 7.1) | [`LampertiTransform.lean`](Papers/arxiv_2101_03250/LampertiTransform.lean) | `lampertiH`, `lampertiHInv`, `lampertiDrift`, `isC12HalfPlane_lampertiH`, `lampertiHExtended`, `isLocallyLipschitzHalfPlane_lampertiDrift`, `hasLinearGrowth_lampertiDrift`, `RegimeSDEAssump3`, `regimeSDEAssump3_of_secondEntryLipschitz` |
| Section 3.1 (Theorem 3.1, Remark 3.2) & Section 4 (Eq. (4.3)) | [`LampertiSDE.lean`](Papers/arxiv_2101_03250/LampertiSDE.lean) | `IsRegimeSwitchingSDESol`, `isRegimeSwitchingSDESol_of_isItoProcess`, `exists_isRegimeSwitchingSDESol_naturalJointFiltration`, `lampertiTransform_sde`, `lampertiTransform_injective`, `recover_from_lampertiTransform`, `lampertiTransform_wongZakai_bv`, `lampertiTransform_wongZakai_ode` |
| Section 3.2, Pathwise ODE & Theorem 3.4 | [`PathwiseConstruction.lean`](Papers/arxiv_2101_03250/PathwiseConstruction.lean) | `ode_apriori_bound`, `ode_unique_on`, `exists_continuous_ode_sol`, `lampertiFlowY`, `lampertiJumpSol`, `lampertiJumpSol_unique`, `ae_eq_lampertiHInv_lampertiJumpSol`, `regimeSwitchingSDE_pathwise_unique` |
| Section 4.1, Assumption 4 & Lemma 4.3 | [`PoissonTail.lean`](Papers/arxiv_2101_03250/PoissonTail.lean) | `HasJumpTailBound`, `RegimeSDEAssump4`, `hasJumpTailBound_of_stochasticallyDominated_poisson`, `regimeSDEAssump4_of_stochasticallyDominated_poisson` |
| Appendix Section 7.2 (Lemma 7.2) & Section 4.2 (Theorem 4.6 cutoff asymptotics) | [`LambertAppendix.lean`](Papers/arxiv_2101_03250/LambertAppendix.lean) | `lambertRateFun`, `lambertRateInv`, `lambertRateEquiv`, `isEquivalent_lambertRateInv`, `tendsto_rpow_lambertRateInv_mul_rpow_neg_zero`, `exp_neg_lambertRateInv_eq_rpow_neg` |
| Section 1 (Eq. (1.2)) & Section 4 (Proposition 4.1, Eq. (4.1)) | [`WongZakaiApprox.lean`](Papers/arxiv_2101_03250/WongZakaiApprox.lean) | `wongZakaiApproxX`, `continuousOn_wongZakaiApproxX`, `wongZakaiApproxX_solves_ode`, `wongZakaiApproxX_unique`, `IsWongZakaiSDESol`, `wongZakaiApproxX_isWongZakaiSDESol_of_hasDerivWithinAt`, `wongZakaiApproxX_unique_bv`, `smoothGridApprox` |
| Section 1 (Theorem 1.1), Section 4.2 (Lemma 4.4, Theorems 4.5--4.6), Section 5 (Proposition 5.1, Remark 5.2), Section 6 (MMBM) | [`ConvergenceRates.lean`](Papers/arxiv_2101_03250/ConvergenceRates.lean) | `lampertiFlowY_diff_le`, `lampertiJumpSol_diff_le_of_jumpCount_eq`, `supNormOn_wongZakai_sub_le`, `wongZakai_mmsde_convergence_rate`, `wongZakai_mmsde_sol_convergence_rate`, `wongZakai_mmsde_sol_ae_tendsto`, `wongZakai_mmsde_sol_ae_tendsto_seq`, `telegraphProcess`, `canonicalTelegraphProcess`, `mmbm_telegraph_sol_convergence_rate`, `mmbm_telegraph_sol_ae_tendsto`, `exists_wongZakai_mmsde_sol_witness` |
| Formalization Notes 1--5 | [`ErrataCounterexamples.lean`](Papers/arxiv_2101_03250/ErrataCounterexamples.lean) | `HasOneSidedLinearGrowth`, `negSqDrift`, `negSqBlowupSol`, `erratum2_poisson_nonpos_gamma0`, `erratum3GridApprox`, `erratum3Driver`, `exists_erratum3_uncountable_wongZakai_counterexample`, `horizonCounterexampleJump`, `erratum5_lampertiInitial_ne_x0` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms
```

## Formalization Notes

This section records statement discrepancies identified while formalizing Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with convergence rate for stochastic differential equations with regime switching* (`arXiv:2101.03250v2`, compiled source `On_Wong_Zakai_approximations_for_MMSDE.tex`). All counterexamples and repaired statements below are formalized and verified under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_03250/ErrataCounterexamples.lean) and [`PoissonTail.lean`](Papers/arxiv_2101_03250/PoissonTail.lean).

### 1. One-Sided vs. Two-Sided Linear Growth Condition (Section 2, line 389)

- **Source statement (`arXiv:2101.03250v2`, Section 2, line 389)**: A function $g : \mathbb{R}_+ \times \mathbb{R} \to \mathbb{R}$ is defined to be *linearly growing* if there exists $E > 0$ such that
  $$g(t, x) \le E(1 + t + |x|) \quad \forall t \ge 0,\; x \in \mathbb{R},$$
  omitting the absolute value $|g(t, x)|$ on the left-hand side.
- **Discrepancy**: Under the literal one-sided inequality, a smooth, locally Lipschitz drift can decrease quadratically as $x \to -\infty$ and blow up in finite time, failing to admit a global solution on $[0, \infty)$.
- **Formal counterexample (`ErrataCounterexamples.lean`)**: For `negSqDrift t x := -x ^ 2` on $\mathbb{R}_+ \times \mathbb{R}$, we prove `hasOneSidedLinearGrowth_negSqDrift` (with $E = 1$), `isC12_negSqDrift`, and `isLocallyLipschitzHalfPlane_negSqDrift`, while `not_hasLinearGrowth_negSqDrift` shows that two-sided linear growth fails and `negSqBlowupSol_integral_eq` together with `tendsto_abs_negSqBlowupSol_atTop` and `not_exists_global_sol_negSqDrift` establish that $y(t) = -1 / (1 - t)$ solves $y(t) = -1 + \int_0^t g(s, y(s))\,\mathrm{d}s$ on $[0, 1)$ and diverges as $t \to 1^-$.
- **Repaired formulation**: `HasLinearGrowth` in [`Regularity.lean`](Papers/arxiv_2101_03250/Regularity.lean) uses the standard two-sided bound $|g(t, x)| \le E(1 + t + |x|)$ (`HasLinearGrowth.hasOneSidedLinearGrowth` shows this implies the one-sided inequality).

### 2. Sign of $\gamma_0 = \log c + 1$ in Lemma 4.3 vs. Assumption 4 (Section 4.1)

- **Source statement (`arXiv:2101.03250v2`, Section 4.1, Assumption 4 and Lemma 4.3)**: Assumption 4 requires the existence of $\gamma_0 > 0$ such that $\mathbb{P}(N > n) = o(e^{-n(\log n - \gamma_0)})$. Lemma 4.3 states that if $N$ is stochastically dominated by $N^* \sim \mathrm{Poisson}(c)$ with $c < \infty$, then Assumption 4 holds with $\gamma_0 = \log c + 1$.
- **Discrepancy**: For $0 < c \le e^{-1}$ (and at $c = 0$, where $\log 0$ is undefined), the Stirling tail bound holds with parameter $\log c + 1$, but $\log c + 1 \le 0$, violating the explicit requirement $\gamma_0 > 0$ in Assumption 4 (and rendering $f_{\gamma_0, q} : [e^{\gamma_0}, \infty) \to [1, \infty)$ defined on a domain extending below $1$ when $\gamma_0 < 0$).
- **Formal counterexample (`PoissonTail.lean` & `ErrataCounterexamples.lean`)**: `log_add_one_pos_iff_exp_neg_one_lt` characterizes $\log c + 1 > 0 \iff e^{-1} < c$, and `exists_poissonMeasure_not_pos_log_add_one` / `erratum2_poisson_nonpos_gamma0` verify on `MeasureTheory.poissonMeasure (Real.exp (-1))` that `HasJumpTailBound` holds at $\gamma_0 = \log c + 1$ while $\neg (0 < \gamma_0)$.
- **Repaired formulation**: By monotonicity of $e^{-n(\log n - \gamma_0)}$ in $\gamma_0$ (`HasJumpTailBound.mono`), `HasJumpTailBound.regimeSDEAssump4` upgrades any parameter $\gamma_0 \in \mathbb{R}$ to $\max(\gamma_0, 1) > 0$, yielding `regimeSDEAssump4_of_stochasticallyDominated_poisson` and `erratum2_poisson_repair` for all $c \in \mathbb{R}_{\ge 0}$.

### 3. Uncountable Continuous-$\lambda$ Almost-Sure Convergence in Theorem 1.1(i) (Section 1)

- **Source statement (`arXiv:2101.03250v2`, Section 1, Theorem 1.1)**: Under Assumptions 1–4 and the per-$\lambda$ super-polynomial rate hypothesis $\mathbb{P}(\sup_{t \in [0, T]} |F^\lambda_t - B_t| \ge \alpha \delta(\lambda)) = o(\lambda^{-q})$ for each fixed $\lambda > 0$, Theorem 1.1(i) concludes that $\{\mathcal{X}^\lambda\}_{\lambda > 0}$ converges strongly (i.e., $\lim_{\lambda \to \infty} \sup_{t \in [0, T]} |X^\lambda_t - X_t| = 0$ almost surely) as continuous real $\lambda \to \infty$, without assuming pathwise continuity in $\lambda$ or restricting to a countable sequence $\lambda_n \to \infty$.
- **Discrepancy**: Each individual $\lambda > 0$ permits a $\mathbb{P}$-null exceptional set, and an uncountable union of $\mathbb{P}$-null sets indexed by $\lambda \in (0, \infty)$ need not have measure zero.
- **Formal counterexample (`ErrataCounterexamples.lean`)**: On a genuine continuous filtered standard Brownian motion `(Ω, ℱ, P, W)` (`IsFilteredPreBrownianReal ℱ W P`) with $\mu = 0$, $\sigma = 1$, $x_0 = 0$, $J = \mathrm{false}$ (satisfying `RegimeSDEAssump1`--`4`), and $X = W$ (solving `IsRegimeSwitchingSDESol`), let `erratum3GridApprox W lam t ω` be the piecewise-constant-in-$\lambda$ cubic-Hermite grid approximation `smoothGridApprox (W · ω) (⌊max λ 1⌋₊ ^ 2) t - smoothGridApprox (W · ω) (⌊max λ 1⌋₊ ^ 2) 0`, and perturb it on the $\mathbb{P}$-null event $\{\omega \mid \mathrm{fract}(W_1(\omega)) = \mathrm{fract}(\lambda)\}$ to `erratum3Driver W lam t ω := erratum3GridApprox W lam t ω + if Int.fract (W 1 ω) = Int.fract lam then (t : ℝ) else 0` (`exists_erratum3_uncountable_wongZakai_counterexample`). Then $X^\lambda = F^\lambda$ satisfies `IsWongZakaiSDESol` for all $\lambda, \omega$ (`isWongZakaiSDESol_erratum3Driver`), satisfies $\mathbb{P}(\sup_{t \in [0, 1]} |F^\lambda_t - W_t| \ge \delta(\lambda)) = o(\lambda^{-q})$ at $\delta(\lambda) = (\max \lambda\, 1)^{-1/4} \to 0$ (`isLittleO_erratum3Driver_rate`), and yet fails continuous-$\lambda$ uniform convergence $\mathbb{P}$-almost surely along $\lambda_n = n + \mathrm{fract}(W_1(\omega))$ (`ae_not_tendsto_erratum3Driver`).
- **Repaired formulation**: Passing to any diverging countable sequence $\lambda_n \to \infty$ with $\sum_n \lambda_n^{-2} < \infty$ (e.g. $\lambda_n = n + 1$) yields summable driver-error tail probabilities from the $o(\lambda^{-2})$ rate hypothesis and hence almost-sure convergence via Borel--Cantelli under only $\delta(\lambda) \to 0$ (`ae_tendsto_countable_erratum3Driver`, `wongZakai_mmsde_ae_tendsto_seq`, and `wongZakai_mmsde_sol_ae_tendsto_seq` in [`ConvergenceRates.lean`](Papers/arxiv_2101_03250/ConvergenceRates.lean)), while almost-sure pathwise convergence $\sup_{t \in [0, T]} |F^\lambda_t(\omega) - B_t(\omega)| \to 0$ as continuous $\lambda \to \infty$ implies $\sup_{t \in [0, T]} |X^\lambda_t(\omega) - X_t(\omega)| \to 0$ almost surely (`wongZakai_mmsde_sol_ae_tendsto`).

### 4. Horizon $[0, 1]$ vs. $[0, T]$ in Assumption 4 (Section 4.1, Eq. (4.7) & Section 5, Remark 5.2)

- **Source statement (`arXiv:2101.03250v2`, Section 4.1, Eq. (4.7) and Assumption 4; Section 5, Remark 5.2)**: Assumption 4 is formulated specifically for $N := \#\{s \in (0, 1] : J_s \neq J_{s^-}\}$ on the unit interval $(0, 1]$, and Remark 5.2 states that the generalization of Theorem 4.6 and Proposition 5.1 from $T = 1$ to arbitrary $T > 0$ is straightforward without stating Assumption 4 on $(0, T]$.
- **Discrepancy**: Controlling jump counts on $(0, 1]$ places no restriction on jump activity over $(1, T]$ for $T > 1$.
- **Formal counterexample (`ErrataCounterexamples.lean`)**: On `(ℕ, poissonMeasure 1)`, the càdlàg jump process `horizonCounterexampleJump` (`isCadlagJumpPath_horizonCounterexampleJump`) has $0$ jumps on $(0, 1]$ (`jumpCount_horizonCounterexampleJump_one`, hence `regimeSDEAssump4_horizonCounterexampleJump_one`), while on $(0, 2]$ it has at least $2^\omega - 1$ jumps (specifically $2^\omega$ jumps for $\omega \ge 1$, counting the jump back to `false` at $t = 2$; `pow_sub_one_le_jumpCount_horizonCounterexampleJump_two`), whose tail decays like $1 / \lfloor \log_2 n \rfloor!$ and fails Assumption 4 at $T = 2$ (`not_regimeSDEAssump4_horizonCounterexampleJump_two`).
- **Repaired formulation**: Hypothesis `RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T)` is stated directly on the target horizon $(0, T]$ (`regimeSDEAssump4_of_horizon_mono` shows this implies Assumption 4 on all smaller horizons $T_1 \le T_2$).

### 5. Initial Value $S_0 = h_{J_0}(0, x_0) = 0 \ne x_0$ (Section 3.2 & Section 4)

- **Source statement (`arXiv:2101.03250v2`, Section 3.2, recursive construction preceding Theorem 3.4; Section 4, recursive construction preceding Section 4.1)**: While Theorem 3.1 and Eq. (4.3) correctly state $L_0 = h_{J_0}(0, x_0)$ and $L^\lambda_0 = h_{J_0}(0, x_0)$ (with $X_0 = X^\lambda_0 = x_0$ in Proposition 4.1), the recursive pathwise constructions of $\mathcal{S}$ in Section 3.2 and $\mathcal{S}^\lambda$ in Section 4 set the initial conditions to $S_0 = x_0$ and $S^\lambda_0 = x_0$.
- **Discrepancy**: By definition (Section 3.1, Eq. (3.1)), $h_i(t, x) := \int_{x_0}^x \frac{1}{\sigma_i(t, y)}\,\mathrm{d}y$, so $S_0 = h_{J_0}(0, x_0) = \int_{x_0}^{x_0} \sigma_{J_0}(0, y)^{-1}\,\mathrm{d}y = 0$, which equals $x_0$ only when $x_0 = 0$.
- **Formal counterexample (`ErrataCounterexamples.lean`)**: On `E = Unit` with $\sigma_i(t, y) = 1$ (which satisfies `RegimeSDEAssump1` and `RegimeSDEAssump2` with $(v, V) = (1/2, 2)$) and $x_0 = 1$, `erratum5_lampertiInitial_ne_x0` establishes `lampertiH σ x₀ () 0 x₀ = 0` and `lampertiH σ x₀ () 0 x₀ ≠ x₀`.
- **Repaired formulation**: `lampertiH_self` in [`LampertiTransform.lean`](Papers/arxiv_2101_03250/LampertiTransform.lean) and `erratum5_lampertiInitial_repair` in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_03250/ErrataCounterexamples.lean) state the exact initial conditions $S_0 = h_{J_0}(0, x_0) = 0$ and $X_0 = h_{J_0}^{-1}(0, 0) = x_0$.

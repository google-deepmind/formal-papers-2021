# Why the 1-Wasserstein Distance Is the Area Between the Two Marginal CDFs (`arXiv:2111.03570v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical results in Marco De Angelis and Ander Gray, *"Why the 1-Wasserstein distance is the area between the two marginal CDFs"* (`arXiv:2111.03570v1`, submitted 2021-11-05).

## Formalization Notes

The notes below record two technical discrepancies identified during formalization of the compiled source `why.tex` (`arXiv:2111.03570v1`, submitted 2021-11-05), together with formal Lean 4 counterexamples on genuine probability measures and the amended statements proved in `Papers/arxiv-2111.03570/StochasticDominance.lean`.

---

### 1. Missing Finite First-Moment Hypotheses in Proposition 3.2

- **Source location**: `why.tex`, Section 3, Proposition 3.2 (lines 213–218; proof lines 220–231).
- **Statement in compiled text**: For any two real random variables $X, Y \in \mathbb{R}$ satisfying $X \succ Y$, the proposition states
  $$W_1(X, Y) = \mathbb{E} X - \mathbb{E} Y,$$
  splitting $\int_{[0, 1]} (F_X^{-1}(u) - F_Y^{-1}(u)) \, du = \int_{[0, 1]} F_X^{-1}(u) \, du - \int_{[0, 1]} F_Y^{-1}(u) \, du$ on line 226 without assuming $\mathbb{E}|X| < \infty$ or $\mathbb{E}|Y| < \infty$.
- **Note**: Even when $W_1(X, Y)$ is finite and $F_X^{-1}(u) > F_Y^{-1}(u)$ holds strictly for every $u \in (0, 1)$, the individual marginal expectations $\mathbb{E}[X]$ and $\mathbb{E}[Y]$ can diverge to $+\infty$, leaving $\mathbb{E}[X] - \mathbb{E}[Y]$ undefined in $\mathbb{R}$ (and evaluating to $0 - 0 = 0$ under Lean's totalized Bochner integral convention).
- **Formal counterexample (`Papers.arxiv_2111_03570.erratum_prop_dominance_infinite_mean`)**:
  Let $\nu = \mathrm{Pareto}(1, 1)$ on $[1, \infty)$ (`ProbabilityTheory.paretoMeasure 1 1`) and $\mu = \nu.\mathrm{map}\,(y \mapsto y + 1)$ on $[2, \infty)$. Then:
  1. Both $\mu$ and $\nu$ are atomless Borel probability measures on $\mathbb{R}$ (`IsProbabilityMeasure`, `NullSingletonClass`).
  2. For every $u \in (0, 1)$, $\nu.\mathrm{quantile}\,u = (1 - u)^{-1} < (1 - u)^{-1} + 1 = \mu.\mathrm{quantile}\,u$, so strict quantile dominance `QuantileDominates μ ν` holds (`quantileDominates_shift_paretoMeasure_one`).
  3. Their 1-Wasserstein distance is finite and equal to $1$: `wassersteinOne μ ν = 1` (`wassersteinOne_shift_paretoMeasure_one`).
  4. Neither distribution has a finite first moment (`not_integrable_id_paretoMeasure_one`, `not_integrable_id_shift_paretoMeasure_one`), so in Lean's Bochner integral `(wassersteinOne μ ν).toReal = 1 ≠ 0 = ∫ x, x ∂μ - ∫ y, y ∂ν`.
- **Amended formalization**:
  - **Unconditional extended-real identity** (`wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates`): for any probability measures $\mu, \nu$ satisfying `WeakQuantileDominates μ ν` (and hence under `QuantileDominates μ ν`),
    `wassersteinOne μ ν = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u - ν.quantile u)`.
  - **Repaired finite-mean identity** (`prop_dominance` and `wassersteinOne_toReal_eq_sub_of_weakQuantileDominates`): under the explicit integrability hypotheses `Integrable id μ` and `Integrable id ν`,
    `(wassersteinOne μ ν).toReal = ∫ x, x ∂μ - ∫ y, y ∂ν`.

---

### 2. Boundary Points $u \in [0, 1]$ vs. $u \in (0, 1)$ in Definition 3.1

- **Source location**: `why.tex`, Section 3, Definition 3.1 (*Stochastic dominance*, lines 207–211).
- **Statement in compiled text**: Defines $X \succ Y$ by requiring
  $$F_X^{-1}(u) > F_Y^{-1}(u), \quad \text{for } u \in [0, 1].$$
- **Note**: Under the generalized inverse $F^{-1}(u) = \inf\{x \in \mathbb{R} : F(x) \ge u\}$ (and under Lean's `MeasureTheory.Measure.quantile`), at $u = 0$ the set $\{x \in \mathbb{R} : F(x) \ge 0\}$ is all of $\mathbb{R}$ for every distribution, so $F_X^{-1}(0) = -\infty = F_Y^{-1}(0)$ in $\overline{\mathbb{R}}$ (and `μ.quantile 0 = 0 = ν.quantile 0` in $\mathbb{R}$). Moreover, even under the right-continuous endpoint convention $F^{-1}(0) = \underline{x}$ and $F^{-1}(1) = \overline{x}$, any two distributions supported on all of $\mathbb{R}$ (such as $X \sim \mathcal{N}(1, 1)$ and $Y \sim \mathcal{N}(0, 1)$) satisfy $F_X^{-1}(u) > F_Y^{-1}(u)$ for every $u \in (0, 1)$, yet have equal endpoints $-\infty = -\infty$ at $u = 0$ and $+\infty = +\infty$ at $u = 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2111_03570.erratum_def_dominance_boundary_zero` and `erratum_def_dominance_ereal_boundary_zero`: prove that for *every* pair of probability measures $\mu, \nu$ on $\mathbb{R}$, the strict inequality fails at $u = 0$ in both $\mathbb{R}$ and $\overline{\mathbb{R}}$.
  - `Papers.arxiv_2111_03570.erratum_def_dominance_normal_endpoints`: proves that for $\mu = \mathcal{N}(1, 1)$ and $\nu = \mathcal{N}(0, 1)$, `QuantileDominates μ ν` holds across all $u \in (0, 1)$ and $W_1(\mu, \nu) = 1$, while the boundary conditions fail at both $u = 0$ and $u = 1$.
- **Amended formalization**: `QuantileDominates` quantifies over $u \in (0, 1)$ (`Set.Ioo (0 : ℝ) 1`), which matches the Lebesgue support of the uniform law in Section 2 and is equivalent (in its weak form `WeakQuantileDominates`) to first-order CDF stochastic dominance $\forall x \in \mathbb{R},\ F_\mu(x) \le F_\nu(x)$ (`weakQuantileDominates_iff_stochasticDominates`).

---

### 3. Minor Source Typography Notes (Not Flagged as Mathematical discrepancies)

- Line 66 writes $\int_{\mathcal{X}} d(x,y)^p \, d\pi(x,y)$ where $\pi$ is a coupling on $\mathcal{X} \times \mathcal{X}$.
- Line 239 writes $\overline{x} = \inf_{\mathbb{R}}\{x : F_Y(x) = 1\}$ with $F_Y$ for $F_X$, and Section 4 uses "finite support" to mean compact/bounded support $[\underline{x}, \overline{x}]$ (`HasBoundedSupport`).

## Source & Attribution

- **Title**: *Why the 1-Wasserstein distance is the area between the two marginal CDFs*
- **Author(s)**: Marco De Angelis, Ander Gray
- **Copyright**: Copyright © 2021 Marco De Angelis, Ander Gray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03570 (`arXiv:2111.03570`, `v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: All probability measures on $\mathbb{R}$ (including measures with atoms) are supported via generalized quantile inverses and Rüschendorf's randomized distributional transform; both extended-real (`ℝ≥0∞`, unconditional) and real-valued Bochner (`ℝ`, under finite first-moment hypotheses) formulations are proved.
- **Figure 1**: The external Encapsulated PostScript graphic `fig/copulas.eps` referenced in `why.tex` is not present in the arXiv source tarball, but its full mathematical content—the pointwise and integral Fréchet–Hoeffding envelope $M \le C \le W$ for the Vallender integrand and the concrete marginal pair $X \sim \mathcal{N}(15, 1)$, $Y \sim U(12, 16)$—is formalized in `Papers/arxiv_2111_03570/MainTheorem.lean`.

## Module Overview & Source Correspondence

| Source Reference | Mathematical Content | Lean Module & Key Declarations |
| --- | --- | --- |
| Section 1, Definition 1.1 | General $p$-Wasserstein metric on a pseudometric space via couplings and random variables | `CopulaTransport`: `wassersteinDistGeneral`, `wassersteinDistGeneral_eq_iInf_coupling`, `wassersteinDistGeneral_eq_iInf_rv` |
| Section 1, Definition 1.2 | 1-Wasserstein distance on $\mathbb{R}$ with Euclidean cost | `CopulaTransport`: `wassersteinOne`, `wassersteinOne_eq_iInf_coupling`, `wassersteinOne_eq_iInf_rv` |
| Section 1, Definition 1.3 | Copula-induced couplings, Sklar representation, and infimum over bivariate copulas | `CopulaTransport`: `copulaCoupling`, `jointCdf_copulaCoupling`, `exists_copulaCoupling_eq`, `wassersteinOne_eq_iInf_copulaCoupling`, `wassersteinOne_toReal_eq_iInf_copulaCoupling` |
| Section 1, Eq. (1) | Quantile-square representation over $[0, 1]^2$ against copula measure $dC(u, v)$ | `CopulaTransport`: `wassersteinOne_eq_iInf_copula_quantile`, `wassersteinOne_toReal_eq_iInf_copula_quantile` |
| Section 2, Eqs. (3)–(4), Remark | Quantile integral $\int_{[0,1]^2} \|F_\mu^{-1}(u) - F_\nu^{-1}(v)\|\,dC(u,v)$ and Vallender's formula $\int_{\mathbb{R}} (F_\mu(t) + F_\nu(t) - 2C(F_\mu(t), F_\nu(t)))\,dt$ | `CopulaTransport`: `lintegral_enorm_sub_copulaCoupling_eq_quantile`, `lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub`, `lintegral_enorm_sub_copulaCoupling_eq_vallender`, `integral_abs_sub_copulaCoupling_eq_vallender` |
| Section 2, Eq. (5) | Pointwise Fréchet–Hoeffding integrand inequality $W \le C \le M$ and collapse to $\|F_\mu(t) - F_\nu(t)\|$ at $C = M$ | `MainTheorem`: `vallenderIntegrand_frechetUpper_le`, `vallenderIntegrand_le_frechetLower`, `vallenderIntegrand_frechetUpper_eq_abs_sub` |
| Section 2, Proof of Theorem 2.1 | Optimality of $M$ among all copulas and diagonal reduction to $\int_0^1 \|F_\mu^{-1}(u) - F_\nu^{-1}(u)\|\,du$ | `MainTheorem`: `lintegral_enorm_sub_frechetUpper_le`, `integral_abs_sub_frechetUpper_le`, `lintegral_enorm_sub_frechetUpper_eq_diagonal`, `integral_abs_sub_frechetUpper_eq_diagonal` |
| Section 2, Theorem 2.1, Eq. (2) | Attainment of $W_1$ at $C = M$, quantile integral on $[0, 1]$, and area $\int_{\mathbb{R}} \|F_\mu(t) - F_\nu(t)\|\,dt$ between CDFs | `MainTheorem`: `copulaCoupling_frechetUpper_attains_wassersteinOne`, `wassersteinOne_eq_lintegral_quantile_sub`, `wassersteinOne_toReal_eq_intervalIntegral_quantile_sub`, `wassersteinOne_eq_lintegral_cdf_sub`, `wassersteinOne_toReal_eq_integral_cdf_sub`, `th_main` |
| Section 2, Figure 1 | Gaussian–uniform benchmark $X \sim \mathcal{N}(15, 1)$, $Y \sim U(12, 16)$ under Fréchet–Hoeffding bounds | `MainTheorem`: `wizardNormal`, `wizardUniform`, `wizard_hat_integrand_bounds`, `wizard_hat_area_ordering`, `wizard_hat_strict_area_ordering` |
| Section 3, Definition 3.1 | First-order quantile stochastic dominance on $(0, 1)$ and equivalence with CDF order $F_\mu \le F_\nu$ | `StochasticDominance`: `QuantileDominates`, `WeakQuantileDominates`, `StochasticDominates`, `weakQuantileDominates_iff_stochasticDominates` |
| Section 3, Proposition 3.2 | Under stochastic dominance and finite first moments, $W_1(\mu, \nu) = \mathbb{E}[X] - \mathbb{E}[Y]$ (plus unconditional `ℝ≥0∞` form and counterexamples) | `StochasticDominance`: `wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates`, `prop_dominance`, `erratum_prop_dominance_infinite_mean`, `erratum_def_dominance_boundary_zero` |
| Section 4, Definition 4.1 | Lower and upper support endpoints $\underline{x}, \overline{x}$ and bounded support $X \in [\underline{x}, \overline{x}]$ a.s. | `SupportBounds`: `lowerSupportEndpoint`, `upperSupportEndpoint`, `HasBoundedSupport`, `ae_mem_Icc_supportEndpoints`, `hasBoundedSupport_iff_exists_ae_mem_Icc` |
| Section 4, Proposition 4.2 | When $\overline{y} < \underline{x}$ or $\overline{x} < \underline{y}$, $\{\mathbb{E}_C \|X - Y\| : C \in \mathcal{C}\}$ is a singleton equal to $\|\mathbb{E}[X] - \mathbb{E}[Y]\| = W_1(\mu, \nu)$ | `SupportBounds`: `copulaExpectationSet`, `copulaExpectationSet_eq_singleton_of_disjoint`, `wassersteinEDist_one_toReal_of_disjoint`, `prop_no_overlap` |

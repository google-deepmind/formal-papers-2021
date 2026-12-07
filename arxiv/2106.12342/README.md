# Pitt inequality for the linear structurally damped $\sigma$-evolution equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khaldi Saïd, *"Pitt inequality for the linear structurally damped $\sigma$-evolution equations"*, `arXiv:2106.12342v1` (2021), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Endpoint Inclusion in Remark 1.2 (Section 1, lines 171–173)

- **Source location**: `arXiv:2106.12342v1`, Section 1 (`Introduction and main results`), Remark 1.2 (`main.tex`, lines 171–173).
- **Note**: Remark 1.2 states that for $\delta > 0$, the Pitt dimension threshold $\frac{2m\delta}{m - 1}$ is strictly less than the unweighted threshold $\frac{4m\delta}{2 - m}$ if and only if $m \in \left[\frac{4}{3}, 2\right)$, whereas $\frac{4m\delta}{2 - m} \le \frac{2m\delta}{m - 1}$ for $m \in \left(1, \frac{4}{3}\right]$. At the left endpoint $m = \frac{4}{3}$, the two expressions are equal:
  $$\frac{2 \cdot \frac{4}{3} \cdot \delta}{\frac{4}{3} - 1} = 8\delta = \frac{4 \cdot \frac{4}{3} \cdot \delta}{2 - \frac{4}{3}},$$
  so the strict inequality $\frac{2m\delta}{m - 1} < \frac{4m\delta}{2 - m}$ holds if and only if $m$ lies in the open interval $\left(\frac{4}{3}, 2\right)$.
- **Formalized counterexample**: `Papers.arxiv_2106_12342.remark_1_2_boundary_counterexample` in [`LinearEstimates.lean`](Papers/arxiv_2106_12342/LinearEstimates.lean) instantiates $\sigma = 2$, $\delta = \frac{1}{2}$ (satisfying $\sigma \ge 1$ and $2\delta \in (0, \sigma)$), and $m = \frac{4}{3} \in \left[\frac{4}{3}, 2\right)$, proving $\neg\left(\frac{2m\delta}{m - 1} < \frac{4m\delta}{2 - m}\right)$.
- **Amended formalization**: `Papers.arxiv_2106_12342.dimension_bound_lt_iff` and `Papers.arxiv_2106_12342.dimension_bound_le_iff` in [`LinearEstimates.lean`](Papers/arxiv_2106_12342/LinearEstimates.lean) prove the sharp equivalences $\frac{2m\delta}{m - 1} < \frac{4m\delta}{2 - m} \iff \frac{4}{3} < m$ and $\frac{4m\delta}{2 - m} \le \frac{2m\delta}{m - 1} \iff m \le \frac{4}{3}$ for all $\delta > 0$ and $m \in (1, 2)$.

## Source & Attribution

- **Title**: *Pitt inequality for the linear structurally damped $\sigma$-evolution equations*
- **Author(s)**: Khaldi Said (Khaldi Saïd)
- **Copyright**: Copyright © 2021 Khaldi Said (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12342 (`arXiv:2106.12342v1`, submitted 2021-06-23, `math.AP`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is a mathematical formalization adapted from `arXiv:2106.12342v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary inequalities, frequency-domain kernel asymptotics, and time-decay estimates of `arXiv:2106.12342v1` for the homogeneous Cauchy problem (Equation `(1.1)`):
$$\partial_t^2 u + (-\Delta)^\sigma u + (-\Delta)^\delta \partial_t u = 0, \qquad
  u(0, x) = u_0(x), \quad \partial_t u(0, x) = u_1(x),$$
where $t \ge 0$, $x \in \mathbb{R}^n$, $\sigma \ge 1$, and $\delta \in (0, \sigma / 2)$:

1. **Function Spaces, Operators, Pitt's Inequality & Hausdorff–Young** (Sections 1–2):
   - Canonical spatial carrier $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), $L^2(\mathbb{R}^n; \mathbb{C})$ (`Lp ℂ 2 volume`), Plancherel Fourier transform `fourierL2`, fractional Laplacian $(-\Delta)^a$ via Fourier multiplier $|\xi|^{2a}$ (Equation `(1.2)`), Sobolev spaces $H^s(\mathbb{R}^n)$, radial power-weighted Lebesgue spaces $L^{\rho, m}(\mathbb{R}^n)$, and Fujita-type critical exponent $p_{\mathrm{crit}}(n, m, \sigma, \delta) = 1 + \frac{2m\sigma}{n - 2m\delta}$ (Equation `(1.5)`).
   - Pitt's inequality for Schwartz functions (Lemma 2.1, Equation `(2.1)`), Hausdorff–Young inequality (Remark 2.2, Equation `(2.2)`), product Hölder inequality $\|fg\|_{L^2} \le \|f\|_{L^{2m/(2-m)}} \|g\|_{L^{m'}}$ (Lemma 2.3), and ball-truncation extensions of Pitt's inequality and Hausdorff–Young to $L^2(\mathbb{R}^n)$.
2. **Characteristic Roots & Frequency-Localized Kernel Estimates** (Section 3):
   - Explicit Fourier solution kernels $K_0(t, \xi), \partial_t K_0(t, \xi), K_1(t, \xi), \partial_t K_1(t, \xi)$ (Equation `(3.1)`), verification of the second-order ODE $\partial_t^2 \hat{u} + |\xi|^{2\delta} \partial_t \hat{u} + |\xi|^{2\sigma} \hat{u} = 0$, low-frequency asymptotics as $|\xi| \to 0$ (Equation `(3.2a)`), intermediate-annulus spectral gap estimates, and high-frequency Sobolev exponential decay as $|\xi| \to \infty$ (Equation `(3.2b)`).
   - Radial exponential scaling bounds in $L^\infty(\mathbb{R}^n)$ and $L^{2m/(2-m)}(\mathbb{R}^n)$ and low-frequency $L^2$ bounds via Hausdorff–Young and Pitt's inequality.
3. **Global Time-Decay Estimates** (Section 1):
   - Physical-space $L^2(\mathbb{R}^n)$ solution `evolutionSol` and time derivative `evolutionSolDeriv` via inverse Plancherel transform, satisfying $u(0, \cdot) = u_0$ and $\partial_t u(0, \cdot) = u_1$.
   - **Proposition (``, Equation `(1.3)`)**: unweighted $(L^m \cap L^2) - L^2$ decay estimates for $m \in [1, 2)$ and $n > \frac{2m(2\delta - a)}{2 - m}$.
   - **Theorem 1.1 (``, Equations `(1.6)`–`(1.11)`)**: improved $(L^m \cap L^2) - L^2$ ($m \in (1, 2)$) and $L^2 - L^2$ ($m = 2$) decay estimates using Pitt's inequality for $u_1 \in L^{2\delta, m}(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$ when $n > \frac{2m\delta}{m - 1}$.
   - **Remark 1.2**: exact equivalence $\frac{2m\delta}{m - 1} < \frac{4m\delta}{2 - m} \iff m \in (\frac{4}{3}, 2)$ (with equality at $m = \frac{4}{3}$; see `## Formalization Notes`).
   - **Corollary (Equations `(1.12)`–`(1.17)`)**: strengthened decay rates when $u_0 \in L^{2\delta, m}(\mathbb{R}^n) \cap H^\sigma(\mathbb{R}^n)$.

## Section-to-Module Mapping

| Source Location | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2, Eq. `(1.2)`, `(1.5)`, Lemmas 2.1–2.3 | [`Preliminaries.lean`](Papers/arxiv_2106_12342/Preliminaries.lean) | `Space`, `L2Space`, `fourierL2`, `fractionalLaplacianLp`, `sobolevHNorm`, `weightedLpNorm`, `criticalExponent`, `pitt_inequality`, `hausdorff_young_schwartz`, `product_inequality` |
| Section 3, Eq. `(3.1)`–`(3.2)` | [`CharacteristicRoots.lean`](Papers/arxiv_2106_12342/CharacteristicRoots.lean) | `charDisc`, `charRootOne`, `charRootTwo`, `solKernelZero`, `solKernelOne`, `solKernelZeroDeriv`, `solKernelOneDeriv`, `fourierSol`, `norm_solKernelZero_lowFreq`, `norm_solKernelOne_lowFreq`, `norm_solKernelZero_highFreq`, `norm_solKernelOne_highFreq` |
| Section 3, lines 281–290, Lemmas 2.1–2.2 in $L^2$ | [`FrequencyEstimates.lean`](Papers/arxiv_2106_12342/FrequencyEstimates.lean) | `exists_radial_exp_Linf_bound`, `exists_radial_exp_Lp_bound`, `exists_pitt_inequality_L2`, `hausdorff_young_L2`, `hausdorff_young_L2_one` |
| Section 3, non-low-frequency & radial combiners | [`FrequencyBounds.lean`](Papers/arxiv_2106_12342/FrequencyBounds.lean) | `norm_solKernel_nonLowFreq`, `exists_highFreq_u0_L2_bound`, `exists_highFreq_u1_L2_bound`, `exists_lowFreq_radial_mult_L2_le_two`, `eLpNorm_lowFreq_twoTerm_le` |
| Section 3, low-frequency $L^2$ estimates | [`LowFrequencyBounds.lean`](Papers/arxiv_2106_12342/LowFrequencyBounds.lean) | `exists_lowFreq_u0_hy_L2_bound`, `exists_lowFreq_u0_hy_L2_bound_one`, `exists_lowFreq_u0_pitt_L2_bound`, `exists_lowFreq_u1_pitt_L2_bound`, `exists_lowFreq_u1_hy_L2_bound` |
| Section 1, Prop., Thm. 1.1, Rmk. 1.2, Cor. | [`LinearEstimates.lean`](Papers/arxiv_2106_12342/LinearEstimates.lean) | `evolutionSol`, `evolutionSolDeriv`, `linear_estimates_unweighted`, `linear_estimates_pitt_sol`, `linear_estimates_pitt_fracLap`, `linear_estimates_pitt_deriv`, `linear_estimates_pitt_L2_sol`, `linear_estimates_pitt_L2_fracLap`, `linear_estimates_pitt_L2_deriv`, `dimension_bound_lt_iff`, `linear_estimates_pitt_weighted_sol`, `linear_estimates_pitt_weighted_fracLap`, `linear_estimates_pitt_weighted_deriv`, `linear_estimates_pitt_weighted_L2_sol`, `linear_estimates_pitt_weighted_L2_fracLap`, `linear_estimates_pitt_weighted_L2_deriv` |
| Package root export | [`../arxiv-2106.12342.lean`](Papers/arxiv_2106_12342/Umbrella.lean) | Re-exports all modules in `namespace Papers.arxiv_2106_12342` |

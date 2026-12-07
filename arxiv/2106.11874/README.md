# Growth Rate of a Stochastic Growth Process Driven by an Exponential Ornstein–Uhlenbeck Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dan Pirjol, *"Growth rate of a stochastic growth process driven by an exponential Ornstein-Uhlenbeck process"* (`arXiv:2106.11874v1`, DOI `10.1063/5.0065342`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Dan Pirjol, *"Growth rate of a stochastic growth process driven by an exponential Ornstein-Uhlenbeck process"* (`arXiv:2106.11874v1`, `paper.tex`, DOI `10.1063/5.0065342`). Each item includes a compiling Lean 4 counterexample on the paper's canonical objects in [`Papers/arxiv_2106_11874/Errata.lean`](Papers/arxiv_2106_11874/Errata.lean) together with the sharp amended statement proved in the formalization.

---

### 1. Upper summation limit in the polynomial expansion of $M_n$ (Section 2, ``, lines 199–203)

* **Source statement (`arXiv:2106.11874v1`, Section 2, ``, lines 199–206)**:
  States *"this expectation can be expressed as a polynomial in $\rho$ of degree $n-1$"* (line 199) and writes
  $$M_n = \mathbb{E}[x_n] = \sum_{k=0}^n \rho^k \sum_{\mathcal{S}_k} e^{\sum_{\{a < b\} \in \mathcal{S}_k} \mathrm{cov}(Z_a, Z_b)} = \sum_{k=0}^{n-1} \rho^k Z_k(n).$$
* **Note**: For the multiplicative growth process $x_{i+1} = (1 + \mu_i) x_i$ with $x_0 = 1$ ($x_n = \prod_{i=0}^{n-1}(1 + \mu_i)$, Appendix Eq. ``), expanding the $n$-fold product yields $2^n$ subset terms over all $k$-element subsets of $\{0, \dots, n-1\}$ for $0 \le k \le n$, as in the middle sum of `` (line 201). Thus $M_n$ is a polynomial of degree $n$ in $\rho$ (including the $k = n$ term $\rho^n \exp(\sum_{0 \le i < j < n} \mathrm{cov}(Z_i, Z_j))$), whereas the prose claim *"degree $n-1$"* (line 199) and the upper summation limit $n - 1$ on the right-hand side $\sum_{k=0}^{n-1} \rho^k Z_k(n)$ (line 203) omit the $k = n$ term for every $n \ge 1$.
* **Counterexample**: [`erratum_sumrho_degree`](Papers/arxiv_2106_11874/Errata.lean) exhibits $n = 2$, $\rho = 1$ for the stationary Ornstein–Uhlenbeck process ($\gamma = 1, \sigma = 1, \tau = 1$), where $\mathbb{E}[x_2]$ exceeds the truncated sum $\sum_{k=0}^{1} \rho^k Z_k(2)$ by the strictly positive $k = 2$ term.
* **Formalized statement**: [`integral_ouGrowthProcess_eq_powerset`](Papers/arxiv_2106_11874/StochasticGrowth.lean) and [`integral_ouGrowthProcess_eq_powersetCard`](Papers/arxiv_2106_11874/StochasticGrowth.lean) express $M_n$ exactly as the sum over all $k$-element subsets of $\{0, \dots, n-1\}$ for $0 \le k \le n$ (`Finset.range (n + 1)`).

---

### 2. Direction of the weak upper bound relative to $\bar{\lambda}(\rho, \beta)$ (Section 4, Remark 5, ``, lines 576–586)

* **Source statement (`arXiv:2106.11874v1`, Section 4, Remark 5, ``, lines 576–586)**:
  $$k(a)\beta + \log(\rho + 1) > \bar{\lambda}(\rho, \beta) \ge \lambda(\rho, \beta).$$
* **Note**: Here $\bar{\lambda}(\rho, \beta) = \lambda_{\mathrm{vdW}}(\lambda_0(a), \rho, \beta)$ is the strong upper bound from `` (using the largest Kac eigenvalue $\lambda_0(a)$), while $k(a)$ is the kernel mean from ``. Since $\lambda_0(a) > k(a)$ for all $a > 0$, $\bar{\lambda}(\rho, \beta)$ grows asymptotically like $\lambda_0(a)\beta$ as $\beta \to \infty$ (since $\lambda_{\mathrm{vdW}}(k, \rho, \beta) > k\beta + \log\rho$), so $k(a)\beta + \log(\rho + 1) > \bar{\lambda}(\rho, \beta)$ fails for sufficiently large $\beta > 0$. By contrast, for $\lambda(\rho, \beta)$ itself, the strict weak upper bound $\lambda(\rho, \beta) < k(a)\beta + \log(\rho + 1)$ holds for all $a > 0$, $\rho > 0$, and $\beta > 0$.
* **Counterexample**: [`erratum_UBweak`](Papers/arxiv_2106_11874/Errata.lean) proves $k(1) \cdot 10000 + \log 2 < \lambda_{\mathrm{vdW}}(\lambda_0(1), 1, 10000)$ at $(a, \rho, \beta) = (1, 1, 10000)$.
* **Formalized statement**: [`lyapunovSup_lt_weak`](Papers/arxiv_2106_11874/LyapunovBoundsAndAsymptotics.lean) proves the strict weak upper bound $\lambda(\rho, \beta) < k(a)\beta + \log(\rho + 1)$ for all $a > 0$, $\rho > 0$, and $\beta > 0$ (with [`lyapunovSup_le_weak`](Papers/arxiv_2106_11874/LyapunovBoundsAndAsymptotics.lean) covering $\beta \ge 0$).

---

### 3. Odd eigenfunction branch in the Kac integral equation (Section 4.1, Proposition 6, ``, lines 621–633)

* **Source statement (`arXiv:2106.11874v1`, Section 4.1, Proposition 6, ``, lines 621–633)**:
  States that the solutions of $\int_0^1 e^{-a|y-x|} f(y)\,dy = \eta f(x)$ are given by $\eta = \frac{2}{a(1 + y^2)}$ where $y$ satisfies $y \tan(ay/2) = 1$.
* **Note**: The equation $y \tan(ay/2) = 1$ characterizes the *even* eigenfunctions $f(x) = \cos(ay(x - 1/2))$ (which include the ground state $y_0(a) \in (0, \pi/a)$ and therefore the largest eigenvalue $\lambda_0(a) = \frac{1}{a^2(1 + y_0(a)^2)}$). The *odd* eigenfunctions $f(x) = \sin(ay(x - 1/2))$ instead satisfy $\tan(ay/2) = -y$ (equivalently $\sin(ay/2) + y\cos(ay/2) = 0$).
* **Counterexample**: [`erratum_propKac_odd_branch`](Papers/arxiv_2106_11874/Errata.lean) exhibits at $a = 1$ a wavenumber $y \in (\pi, 2\pi)$ with an odd eigenfunction of eigenvalue $\frac{2}{1 + y^2}$ for which $y \tan(y/2) \ne 1$.
* **Formalized statement**: [`propKac1_eigenpair_iff`](Papers/arxiv_2106_11874/KacIntegralEquations.lean) gives the complete spectral characterization via the disjunction $y \sin(ay/2) = \cos(ay/2) \;\vee\; \sin(ay/2) + y\cos(ay/2) = 0$, and [`propKac1_largest_eigenvalue`](Papers/arxiv_2106_11874/KacIntegralEquations.lean) confirms that the largest eigenvalue is attained on the even branch at $y_0(a)$.

---

### 4. Missing exponent in the formula for $\lambda_0^{(2)}(a)$ (Section 4.1, ``, line 713)

* **Source statement (`arXiv:2106.11874v1`, Section 4.1, ``, line 713)**:
  $$\lambda_0^{(2)}(a) = \frac{1}{a^2(1 + y_0^{(2)}(a))}.$$
* **Note**: Proposition 7 (``, line 701) gives the unrescaled eigenvalues $\eta_j = \frac{2}{(1 + y_j^2)a}$ with $y_j^2$ squared, so rescaling by $\lambda = \frac{1}{2a}\eta$ (lines 637, 711) yields $\lambda_0^{(2)}(a) = \frac{1}{a^2(1 + (y_0^{(2)}(a))^2)}$, matching the numerical values in Table 2 (``, lines 552–565), the stationary counterpart $\lambda_0(a) = \frac{1}{a^2(1 + y_0^2)}$ in `` (line 509), and the large-$a$ limit $\lim_{a \to \infty} a^2 \lambda_0^{(2)}(a) = 1$ in Section 4.2 (line 764). In `` (line 713), the square on $y_0^{(2)}(a)$ was omitted typographically.
* **Counterexample**: [`erratum_LEV2_missing_square`](Papers/arxiv_2106_11874/Errata.lean) proves at $a = 1$ that $\lambda_0^{(2)}(1) \ne \frac{1}{1^2(1 + y_0^{(2)}(1))}$ because $y_0^{(2)}(1) > \pi/2 > 1$.
* **Formalized statement**: [`kacEigenvalue2`](Papers/arxiv_2106_11874/KacIntegralEquations.lean), [`propKac2_largest_eigenvalue`](Papers/arxiv_2106_11874/KacIntegralEquations.lean), and [`ouKernel2_largest_eigenvalue`](Papers/arxiv_2106_11874/KacIntegralEquations.lean) use $\lambda_0^{(2)}(a) = \frac{1}{a^2(1 + (y_0^{(2)}(a))^2)}$.

---

### 5. Spinodal strip condition for strict root separation $x_1 < x_2$ (Section 4.3, Proposition 8(i), ``, lines 798–811)

* **Source statement (`arXiv:2106.11874v1`, Section 4.3, Proposition 8(i), ``, lines 798–811)**:
  States that for $\beta > \beta_c = 2/k$, the maximizer transitions between $x_2(\rho, \beta)$ (if $\log\rho > -k\beta$) and $x_1(\rho, \beta)$ (if $\log\rho < -k\beta$), *"with $x_1 < x_2$ the smallest and largest solutions of the equation $\log\rho = -2k\beta x + \log\frac{x}{1-x}$."*
* **Note**: For $\beta > 2/k$, the function $g(x) = -2k\beta x + \log\frac{x}{1-x}$ on $(0, 1)$ has two critical points $x_\pm = \frac{1}{2}\left(1 \pm \sqrt{1 - \frac{2}{k\beta}}\right)$ with local maximum $g(x_-)$ and local minimum $g(x_+)$. Distinct solutions $x_1 < x_2$ exist if and only if $\log\rho$ lies in the closed spinodal strip $[g(x_+), g(x_-)]$, i.e., $|\log\rho + k\beta| \le \theta_0(k\beta)$ where $\theta_0(u) = -2u x_- + \log\frac{x_-}{1 - x_-} + u > 0$ (with three distinct roots $x_1 < x_{\mathrm{mid}} < x_2$ on the open strip $|\log\rho + k\beta| < \theta_0(k\beta)$). Outside this strip, the stationary equation has a unique solution in $(0, 1)$, so $x_1 = x_2$.
* **Counterexample**: [`erratum_propCW_strict_ineq`](Papers/arxiv_2106_11874/Errata.lean) exhibits $k = 1$, $\rho = 1$, $\beta = 3 > 2/k = 2$, where $|\log\rho + k\beta| = 3 > \theta_0(3)$ and $\neg(x_1 < x_2)$.
* **Formalized statement**: [`vdwLowerRoot_lt_vdwUpperRoot_iff`](Papers/arxiv_2106_11874/MeanFieldPhaseTransition.lean) proves $x_1 < x_2 \iff |\log\rho + k\beta| \le \theta_0(k\beta)$ for $\beta > 2/k$, and [`exists_three_roots_in_strip`](Papers/arxiv_2106_11874/MeanFieldPhaseTransition.lean) proves the existence of three distinct roots $x_1 < x_- < x_{\mathrm{mid}} < x_+ < x_2$ inside the open strip $|\log\rho + k\beta| < \theta_0(k\beta)$.

## Source & Attribution

- **Title**: *Growth rate of a stochastic growth process driven by an exponential Ornstein-Uhlenbeck process*
- **Author(s)**: Dan Pirjol
- **Copyright**: Copyright © 2021 Dan Pirjol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11874 (`arXiv:2106.11874v1`); DOI: https://doi.org/10.1063/5.0065342; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical theorems, propositions, lemmas, and corollaries of `arXiv:2106.11874v1` (Sections 1–6 and the Appendix, excluding the empirical Monte Carlo numerical plots in Section 5) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2106_11874` and are re-exported by [`Papers/arxiv_2106_11874.lean`](Papers/arxiv_2106_11874/).

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`StochasticGrowth.lean`](Papers/arxiv_2106_11874/StochasticGrowth.lean) | Sections 1–2 | Multiplicative stochastic growth process $x_{i+1} = (1 + \mu_i)x_i$, $x_0 = 1$ (`growthProcess`, `growthProcess_eq_prod`, `ouGrowthProcess`), stationary and zero-initialized Ornstein–Uhlenbeck drivers (`stationaryOU1D`, `zeroInitOU1D`), and all-subset moment expansions (`integral_ouGrowthProcess_eq_powerset`, `integral_ouGrowthProcess_eq_powersetCard`). |
| [`VariationalFunctional.lean`](Papers/arxiv_2106_11874/VariationalFunctional.lean) | Section 3 | Continuum interaction kernels (`ouKernel1`, `ouKernel2`), binary entropy (`ouEntropy`), admissible profiles (`IsAdmissibleProfile`), variational functional $\Lambda[g]$ (`landauFunctional`, `lyapunovSup`), integrability and boundedness (`bddAbove_landauFunctional_image`, `landauFunctional_eq_of_ae_deriv`). |
| [`LyapunovLimit.lean`](Papers/arxiv_2106_11874/LyapunovLimit.lean) | Sections 3, 6 | General variational limit `tendsto_lyapunov_of_kernel`, Theorem 1 (`tendsto_lyapunov_stationaryOU`), Remark 2 (`tendsto_lyapunov_zeroInitOU`), kernel-scaling identities (`landauFunctional_smul_kernel`, `lyapunovSup_smul_kernel`), and explicit scaling witnesses (`exists_stationaryOU_scaling`). |
| [`KacIntegralEquations.lean`](Papers/arxiv_2106_11874/KacIntegralEquations.lean) | Section 4.1, Appendix | Kernel averages (`ouMeanKernel1`, `ouMeanKernel2`), Proposition 6 and Proposition 7 spectral characterizations (`propKac1_eigenpair_iff`, `propKac2_eigenpair_iff`), ground-state eigenvalues (`propKac1_largest_eigenvalue`, `propKac2_largest_eigenvalue`), and Schur quadratic-form bounds (`ouKernel1_quad_le`, `ouKernel2_quad_le`). |
| [`MeanFieldPhaseTransition.lean`](Papers/arxiv_2106_11874/MeanFieldPhaseTransition.lean) | Section 4.3 | Van der Waals objective and supremum (`vdwObjective`, `lyapunovVdW`), Proposition 8 subcritical uniqueness (`prop_CW_subcritical`), supercritical multi-root structure (`prop_CW_supercritical_gt`, `prop_CW_supercritical_lt`, `exists_three_roots_in_strip`), coexistence curve (`prop_CW_coexistence`), and non-differentiability along the coexistence locus (`not_differentiableAt_lyapunovVdW_beta`, `not_differentiableAt_lyapunovVdW_rho`). |
| [`LyapunovBoundsAndAsymptotics.lean`](Papers/arxiv_2106_11874/LyapunovBoundsAndAsymptotics.lean) | Sections 4, 4.2, 6 | Proposition 3 (`lyapunovSup_zero_beta`, `tendsto_lyapunovSup_zero_beta`, `prop_bounds_stationaryOU`), Remark 4 (`prop_bounds_zeroInitOU`, `ouMeanKernel2_small_a_bound`, `tendsto_ouMeanKernel2_zero`), Remark 5 (`lyapunovSup_lt_weak`, `weak_lt_lyapunovVdW`), Section 4.2 large-$a$ asymptotics (`kacRoot1_large_a_bound`, `kacEigenvalue1_large_a_bound`, `tendsto_mul_sq_kacEigenvalue1`, `tendsto_mul_sq_kacEigenvalue2`), and Section 6 Kac–Helfand limit (`tendsto_kacHelfand_lyapunovSup`). |
| [`Errata.lean`](Papers/arxiv_2106_11874/Errata.lean) | Sections 2, 4, 4.1, 4.3 | Compiling Lean 4 counterexamples (`erratum_sumrho_degree`, `erratum_UBweak`, `erratum_propKac_odd_branch`, `erratum_LEV2_missing_square`, `erratum_propCW_strict_ineq`) for the five minor source discrepancies documented in `## Formalization Notes`. |

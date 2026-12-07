# Anti-Concentration of Random Variables from Zero-Free Regions (`arXiv:2102.07699`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Marcus Michelen** and **Julian Sahasrabudhe**, *"Anti-concentration of random variables from zero-free regions"*, `arXiv:2102.07699`, published in *Discrete Analysis* 2022:13 (published 7 October 2022, `DOI: 10.19086/da.38590`, staged source `michelen2022.tex`).

## Source & Attribution

- **Title**: *Anti-concentration of random variables from zero-free regions*
- **Authors**: Marcus Michelen and Julian Sahasrabudhe
- **Source**: `arXiv:2102.07699v2` (published *Discrete Analysis* 2022:13 source `michelen2022.tex`, published 7 October 2022; arXiv revision suffix unrecorded), https://arxiv.org/abs/2102.07699; DOI: https://doi.org/10.19086/da.38590
- **Copyright**: Copyright © 2021–2022 Marcus Michelen and Julian Sahasrabudhe (retained under the Creative Commons Attribution 4.0 International license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: The Lean 4 formalization files in `Papers/arxiv_2102_07699/`, together with this `README.md`, are an AI-generated adaptation translating the mathematical definitions, lemmas, and proofs of the source work into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or by *Discrete Analysis* is implied.

## Scope

All 30 compiled numbered results of `arXiv:2102.07699` (Conjecture 1 through Observation 30 under the paper's unified `theorem` counter), together with the Section 1.3 scaled Bernoulli sharpness construction (root-locus, variance, and point-concentration bounds) and intended-domain non-vacuity witness, are formalized unconditionally with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalized Modules

- [`Defs.lean`](Papers/arxiv_2102_07699/Defs.lean): Closed sectors $S(\alpha, \beta)$ and $S(\delta)$, generating polynomial `pgfPoly`, logarithmic potential `logPotential`, normalized cumulants, structural predicates (`IsSymmetricOnSector`, `IsWeaklyPositiveOnSector`, `IsRotationallyDecreasingOn`, `HasLogGrowthOnSector`), angular difference $\varphi_\gamma$, truncated Mellin transform $H_{M,\tau,u}(s)$, planar Brownian displacements, polar rectangles, and Poisson/Mellin kernels (`polyA`, `polyB`, `logKernelRoot`, `logKernelAngle`).
- [`CumulantSeries.lean`](Papers/arxiv_2102_07699/CumulantSeries.lean): Holomorphic completion of conjugate-symmetric harmonic potentials ($u(e^w) - u(1)$) in terms of normalized cumulants and Fourier trigonometric test-kernel estimates.
- [`CumulantDomination.lean`](Papers/arxiv_2102_07699/CumulantDomination.lean): Quantitative Bergweiler–Eremenko–Sokal cumulant domination (`lem_BES`, `lem_BES_of_summable`, Lemma 9).
- [`PotentialAndCumulants.lean`](Papers/arxiv_2102_07699/PotentialAndCumulants.lean): Equivalence of `pgfPoly` with `TauCeti.Probability.pgf`, potential properties, Observation 5 (`obs_basic_vp_facts`), Rogosinski cumulant decay (Lemma 8, `lem_CumulantDecay`), and conditional variance/CLT bounds under rotational decrease (`lem_Var_and_phi_of_decreasing`, `zero_free_sector_clt_of_decreasing`).
- [`BrownianExitBridge.lean`](Papers/arxiv_2102_07699/BrownianExitBridge.lean): Complex–Euclidean Brownian exit bridge, truncated-sector circular arc exit bound (Lemma 29, `lem_upper_bound` and `lem_upper_bound_printed_exponent`), and polar-rectangle top-ray exit lower bound (Observation 11, `obs_B_motion_hits_side` for $\delta \in (0, 2\pi]$ together with the $\delta = 4\pi$ counterexample `obs_B_motion_hits_side_counterexample_four_pi`).
- [`AppendixPoisson.lean`](Papers/arxiv_2102_07699/AppendixPoisson.lean): Conformal pullback and Brownian exit Poisson-kernel formulas for the upper half-plane (Fact 26, `fact_UHP`), angular sectors (Corollary 27, `cor_poisson_sector`), and sector Poisson integration under logarithmic growth (Lemma 28, `lem_poisson_integration_sector`).
- [`SectorPoisson.lean`](Papers/arxiv_2102_07699/SectorPoisson.lean): Automatic conjugate symmetry and rotational monotonicity on $S(\delta/2)$ (Lemma 7, `lem_decreasing`), polar-rectangle comparison (Lemma 12, `lem_vp_compare`), integral form for $\varphi_\gamma$ (Lemma 13, `lem_IntFormForDiff`), Poisson-kernel lower bound (Lemma 14, `lem_Ratio_PKernel_and_ts`), and $\varphi_{\eta\delta}(1)$ lower bound in terms of $H_{M,\delta}(s)$ (Lemma 10, `lem_phi_at_least_H_r`).
- [`MellinAndTruncation.lean`](Papers/arxiv_2102_07699/MellinAndTruncation.lean): Parity and inversion symmetry of $L_{\theta,\tau}$, small-$s$ cosine limit, rational representation (`logKernelAngle_eq_half_log`), sign-change structure (Lemma 22, `lem_sign_change`), quadratic bounds on $-A_{\theta,\tau}$ (Observation 30, `obs_bound_on_A`, `obs_bound_on_A_explicit`), and local integral estimates (Lemma 23, `lem_small_log_bound`, `lem_small_log_bound_explicit`).
- [`MellinBounds.lean`](Papers/arxiv_2102_07699/MellinBounds.lean): Mellin transform of $\log\|1 - e^{i\theta}t\|$ (Fact 17, `fact_int_formula`), kernel decay (Observation 20, `obs_L_stuff`), full-line and unit-interval limits (Lemma 15 `lem_whole_log_int`, Lemma 21 `lem_int_0_to_1`), root-sum decomposition of $H_{M,\tau}$ (Lemma 16, `lem_L_form`), and truncated Mellin lower bounds (`lem_mainLogBound` Lemma 18, `lem_mainLogBound_explicit`, `lem_mainLogBound2` Lemma 19).
- [`SharpnessAndCorollaries.lean`](Papers/arxiv_2102_07699/SharpnessAndCorollaries.lean): Unconditional variance–potential comparison (Lemma 6, `lem_Var_and_phi`), unconditional zero-free sector CLT (`zero_free_sector_clt`), Obrechkoff's sector root bound (Theorem 25, `thm_Os_thm`), main variance bounds (Theorem 24 `thm_Var_lower_bound_sharper`, Theorem 2 `thm_Var_lower_bound`, Conjecture 1 `conj_lin_var`), quantitative Gaussian flux bound (Corollary 3, `cor_Gauss_flux`), and Littlewood–Offord point-concentration bound (Corollary 4, `cor_LwO`).
- [`SharpnessExample.lean`](Papers/arxiv_2102_07699/SharpnessExample.lean): Section 1.3 scaled Bernoulli sharpness construction (`bernoulliBoolMeasure`, `sharpnessMeasure`, `sharpnessRV`, `sharpness_pgf_eq_pow`, `sharpness_roots_mem`, `sharpness_variance_bounds`, `sharpness_max_prob_bounds`) and joint intended-domain non-vacuity (`sharpness_satisfies_main_theorems`).

## Supporting Upstream Modules

The formalization builds directly on reusable library modules in `PaperLib/`:

- `PaperLib.Analysis.Polynomial.Obrechkoff`: Obrechkoff's 1923 sector root-count theorem for real polynomials with non-negative coefficients (`Polynomial.ncard_roots_abs_arg_le_of_nonneg_coeff`, `Polynomial.card_roots_abs_arg_le_of_nonneg_coeff`).
- `PaperLib.Probability.Moments.Cumulant` and `PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing`: normalized cumulants and Berry–Esseen / Esseen smoothing inequality.
- `PaperLib.Probability.BrownianMotion.{EuclideanExit,EuclideanHarmonicExit,BesselProcess}`: planar Brownian exit times, optional stopping for harmonic functions, and two-dimensional Bessel / polar Brownian tools.

## Section-to-Module Mapping

| Paper Section | Results (Continuous Paper Numbering) | Lean Module |
| :--- | :--- | :--- |
| Section 1.1 (Main Results & Corollaries) | Conjecture 1, Theorem 2, Corollaries 3 & 4 | [`SharpnessAndCorollaries.lean`](Papers/arxiv_2102_07699/SharpnessAndCorollaries.lean) |
| Section 1.3 (Sharpness of Results) | Scaled Bernoulli sharpness family $X = k \sum_{j=1}^m X_j$ & joint non-vacuity | [`SharpnessExample.lean`](Papers/arxiv_2102_07699/SharpnessExample.lean) |
| Section 2 (Basic Definitions and Properties) | Sectors, $f_X$, $u_X$, symmetry, weak positivity, log growth, Observation 5 | [`Defs.lean`](Papers/arxiv_2102_07699/Defs.lean), [`PotentialAndCumulants.lean`](Papers/arxiv_2102_07699/PotentialAndCumulants.lean) |
| Section 3 (Relating $\varphi_\gamma$ to Variance) | Lemmas 6, 7, 8, 9 | [`CumulantSeries.lean`](Papers/arxiv_2102_07699/CumulantSeries.lean), [`CumulantDomination.lean`](Papers/arxiv_2102_07699/CumulantDomination.lean), [`PotentialAndCumulants.lean`](Papers/arxiv_2102_07699/PotentialAndCumulants.lean), [`SectorPoisson.lean`](Papers/arxiv_2102_07699/SectorPoisson.lean), [`SharpnessAndCorollaries.lean`](Papers/arxiv_2102_07699/SharpnessAndCorollaries.lean) |
| Section 4 (Connection to a Mellin Transform) | Lemma 10, Observation 11, Lemmas 12, 13, 14 | [`BrownianExitBridge.lean`](Papers/arxiv_2102_07699/BrownianExitBridge.lean), [`SectorPoisson.lean`](Papers/arxiv_2102_07699/SectorPoisson.lean) |
| Section 5 (A Mellin Transform Calculation) | Lemmas 15 & 16, Fact 17 | [`MellinAndTruncation.lean`](Papers/arxiv_2102_07699/MellinAndTruncation.lean), [`MellinBounds.lean`](Papers/arxiv_2102_07699/MellinBounds.lean) |
| Section 6 (Truncating the Mellin Transform) | Lemmas 18 & 19, Observation 20, Lemmas 21, 22, 23 | [`MellinAndTruncation.lean`](Papers/arxiv_2102_07699/MellinAndTruncation.lean), [`MellinBounds.lean`](Papers/arxiv_2102_07699/MellinBounds.lean) |
| Section 7 (The Proof of Theorem 2) | Theorems 24 & 25 | `PaperLib.Analysis.Polynomial.Obrechkoff`, [`SharpnessAndCorollaries.lean`](Papers/arxiv_2102_07699/SharpnessAndCorollaries.lean) |
| Appendix A (Details from Section 4) | Fact 26, Corollary 27, Lemmas 28 & 29 | [`BrownianExitBridge.lean`](Papers/arxiv_2102_07699/BrownianExitBridge.lean), [`AppendixPoisson.lean`](Papers/arxiv_2102_07699/AppendixPoisson.lean) |
| Appendix B (Calculations from Section 6) | Observation 30 and rational representation of $L_{\theta,\tau}$ | [`MellinAndTruncation.lean`](Papers/arxiv_2102_07699/MellinAndTruncation.lean) |

## Formalization Notes

Below are five formalization notes recording minor statement discrepancies and domain clarifications encountered while formalizing Marcus Michelen and Julian Sahasrabudhe, *"Anti-concentration of random variables from zero-free regions"*, `arXiv:2102.07699` (*Discrete Analysis* 2022:13, published 7 October 2022, `DOI: 10.19086/da.38590`, staged source `michelen2022.tex`), in Lean 4. Numbering follows the paper's continuous `theorem` environment counter (`1` through `30`).

### 1. Observation 11 (Section 4.1)

- **Statement discrepancy (angle upper bound)**: The printed statement writes `δ > 0` without repeating Section 2's standing convention `δ ≤ π` (and is only applied in Lemma 12 with `δ ∈ (0, π)`).
- **Counterexample for `δ ≥ 4π`**: When `δ ≥ 4π`, the polar rectangle
  $$R(\delta, \gamma) = \{\rho e^{i\theta} : \rho \in [e^{-\delta}, e^\delta],\ \theta \in [-\gamma/2, (\delta - \gamma)/2]\}$$
  (with $\gamma = \eta\delta$) has angular span $\delta / 2 \geq 2\pi$ and covers the full closed annulus $\{e^{-\delta} \leq |z| \leq e^\delta\}$. Its boundary consists solely of the inner and outer circles $|z| = e^{-\delta}$ and $|z| = e^\delta$, meeting the ray $\{\arg(z) = (\delta - \gamma)/2\}$ in only two points—a polar set of harmonic measure zero for planar Brownian motion. In `BrownianExitBridge.lean`, `obs_B_motion_hits_side_counterexample_four_pi` proves that the hitting probability vanishes at $\delta = 4\pi, \eta = 1/4$, while `obs_B_motion_hits_side` establishes the uniform lower bound $c_\eta > 0$ for all $\delta \in (0, 2\pi]$.

### 2. Lemma 29 (Appendix A)

- **Formalization note (exponent sign)**: Line 875 prints
  $$\mathbb{P}(B(T) \in S_R^*(0,\delta)) \leq C \left(\frac{r}{R}\right)^{-c/\delta}$$
  for $1 < r < R$, whereas the proof of Lemma 28 on line 886 requires the decaying bound $O(R^{-c/\delta})$ as $R \to \infty$ (since $(r/R)^{-c/\delta} = (R/r)^{c/\delta} > 1$ grows with $R$). Because $0 < r/R < 1$ implies $(r/R)^{c/\delta} \leq (r/R)^{-c/\delta}$, the decaying bound implies the printed inequality. Both the decaying bound (`lem_upper_bound`, used to prove `lem_poisson_integration_sector`) and the literal printed inequality (`lem_upper_bound_printed_exponent`) are proved in `BrownianExitBridge.lean`.

### 3. Lemma 12 (Section 4.1)

- **Formalization note (polar-rectangle non-negativity justification)**: The proof on line 515 invokes Lemma 7 (rotational monotonicity on $S(\delta/2)$) and Observation 5(2) to deduce $\varphi_\gamma \geq 0$ on $R(\delta, \gamma)$ ($\theta \in [-\gamma/2, (\delta - \gamma)/2]$). Directly substituting $\delta/2$ into Observation 5(2) gives $\varphi_\gamma \geq 0$ only on $S(-\gamma/2, \delta/2 - \gamma)$, whose upper angle $\delta/2 - \gamma$ is strictly smaller than $(\delta - \gamma)/2$ for $\gamma = \eta\delta > 0$. The conclusion $\varphi_\gamma \geq 0$ on all of $R(\delta, \gamma)$ remains true and is proved in `SectorPoisson.lean` (`phiGamma_nonneg_on_polarRect`) via pairwise rotational comparison (`lem_decreasing_pair`), using the fact that $\theta + (\theta + \gamma) \leq \delta$ for every $\theta \in [0, (\delta - \gamma)/2]$.

### 4. Corollaries 3 and 4 (Section 1.1)

- **Domain clarification (`1 ≤ n` boundary guard)**: The printed statements (`michelen2022.tex:235` and `michelen2022.tex:254`) take $X \in \{0, \ldots, n\}$ with $p_0 p_n > 0$ without explicitly stating $n \geq 1$. When $n = 0$, $X = 0$ almost surely, so $f_X(z) = 1$ (no roots), $\sigma^2 = \mathrm{Var}(X) = 0$ (making $X^\ast = (X - \mu)\sigma^{-1}$ undefined in Corollary 3), and $n^{-1/2}$ is undefined (evaluating to $0$ under Lean totalization, whereas $\mathbb{P}(X = 0) = 1$). Accordingly, `cor_Gauss_flux` and `cor_LwO` in `SharpnessAndCorollaries.lean` include the explicit non-degeneracy guard `1 ≤ n` (as noted in their docstrings).

### 5. Section 3 Second-Cumulant Display (Equation (5), Section 3)

- **Statement discrepancy (factor of 4 in Equation (5))**: From $u_X(e^w) = \sum_{j \geq 1} a_j \Re(w^j)$ (Equation (4), `michelen2022.tex:407`), evaluating along real $w = t$ gives $a_j = \frac{1}{j!} \frac{d^j}{dt^j} u_X(e^t)\big|_{t=0} = \kappa_j(X)/j!$, so $a_2 = \mathrm{Var}(X)/2$ (equivalently $\mathrm{Var}(X) = 2 a_2$). Equation (5) (`michelen2022.tex:410`), the prose before Lemma 9 (`michelen2022.tex:429`, which prints $|a_2| = 2\mathrm{Var}(X)$), and the proof display on `michelen2022.tex:460` invert this fraction and print $\mathrm{Var}(X) = a_2 / 2$ (or $|a_2| = 2\mathrm{Var}(X)$), which differs from the true value by a factor of $4$ whenever $\mathrm{Var}(X) > 0$. In `PotentialAndCumulants.lean`, `normalizedCumulant_logPotential_two` establishes the true identity $a_2 = \mathrm{Var}(X)/2$, `eq_var_is_2nd_cumulant_counterexample` exhibits a fair Bernoulli random variable on `Bool` (`n = 1`, `Var(X) = 1/4`, `a_2 = 1/8`, `Var(X) ≠ a_2 / 2`), and the proof of Lemma 6 (`lem_Var_and_phi`) absorbs the constant factor into $c > 0$.

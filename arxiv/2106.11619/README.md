# Fluctuations of a swarm of Brownian bees (`arXiv:2106.11619v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The note below records a minor typographical omission identified in the compiled LaTeX source `SSM_revision_final.tex` (`arXiv:2106.11619v2`, published as *Phys. Rev. E* **104**, 054131 (2021)) during formalization, together with its exact formulation and compiling counterexample in `ErrataCounterexamples.lean`.

### 1. Omitted $1 / N$ Prefactor in Figure 1 Caption (`SSM_revision_final.tex:267`)

- **Source text**: In the caption of Figure 1 (label `COMfig`, `SSM_revision_final.tex:266–267`), the dashed small-$\tau$ asymptotic line for the center-of-mass covariance at $N = 2500$ is printed as
  $$g_X(\tau) = 0.6346\dots - 2.4674\dots \,\tau.$$
- **Note**: By Eq. `COM100` (`SSM_revision_final.tex:298`) and Eq. `COM60` (`SSM_revision_final.tex:325`), $g_X(\tau)$ carries an overall factor of $1 / N$, so for $\tau \ge 0$ its small-$\tau$ expansion is
  $$g_X(\tau) = \frac{1}{N}\left(0.6346\dots - \frac{\pi^2}{4}\tau\right) = \frac{1}{N}\left(0.6346\dots - 2.4674\dots\,\tau\right).$$
  The caption formula describes the rescaled quantity $N\,g_X(\tau)$ plotted on the vertical axis of `X_cov_N2500.pdf` rather than $g_X(\tau)$ itself.
- **Formalization & Counterexample**: `Papers.arxiv_2106_11619.hasDerivWithinAt_comCovariance_zero_right` (`CenterOfMass.lean`) proves that the right-hand derivative of $N \cdot g_X(\tau)$ at $\tau = 0^+$ is $-\pi^2 / 4$ (`pi_sq_div_four_bounds`: $2.4674 < \pi^2 / 4 < 2.4675$), and `Papers.arxiv_2106_11619.fig1_caption_prefactor_counterexample` (`ErrataCounterexamples.lean`) proves that at $N = 2500$, the right-hand derivative of $g_X(\tau)$ at $\tau = 0^+$ is $-\pi^2 / (4 \cdot 2500) \ne -\pi^2 / 4$.

## Source & Attribution

- **Title**: *Fluctuations of a swarm of Brownian bees*
- **Author(s)**: Maor Siboni, Pavel Sasorov, Baruch Meerson
- **Copyright**: Copyright © 2021 Maor Siboni, Pavel Sasorov, Baruch Meerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11619 (`arXiv:2106.11619v2`); DOI: https://doi.org/10.1103/PhysRevE.104.054131; Phys. Rev. E 104, 054131 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all analytical results in Sections I–V of the compiled source `SSM_revision_final.tex` (`arXiv:2106.11619v2`): the deterministic free-boundary steady state, conservation-law flux balance, linearized periodic Langevin problem, spectral Green's function expansion, two-time covariance and variance of the swarm center of mass $X(t)$, and two-time covariance, $1/f$-noise logarithmic scaling, and microscopic-cutoff variance of the swarm radius $\ell(t)$. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without extra axioms.

Sections VI and Appendix A report numerical Monte Carlo simulations for $d = 1, 2, 3$ and higher-dimensional heuristic discussion rather than formal analytical theorems, and are accordingly outside the formal theorem scope.

## Formalization Structure

All declarations live in `namespace Papers.arxiv_2106_11619` across seven modules re-exported by `Papers/arxiv-2106.11619.lean`:

1. **`Papers/arxiv-2106.11619/Defs.lean`** (Sections I–III: Eqs. `INT10`–`Ux`, `LAN90`–`LAN150`, `LIN10`–`LIN140`, lines 248–252):
   - Stationary swarm half-width `steadyRadius = π / 2` and particle density `steadyDensity` (`steadyDensity_integral`, `steadyDensity_solves_ode`, `steadyDensity_boundary_flux`).
   - Conservation-law boundary-flux identity `conservation_flux_identity` (Eq. `LAN150`).
   - Linearized periodic eigenvalues `eigenvalue n = 4 * n^2 - 1`, eigenfunctions `cos_eigenfunction`, `sin_eigenfunction` (Eq. `LIN140`), and periodic Green's function `greensFunction` (`greensFunction_oscillatory_summable`).
   - Centered Gaussian space-time white-noise pair structure `IsIndependentSpaceTimeWhiteNoisePair` on $L^2(\mathbb{R} \times \mathbb{R})$ (`spaceTimeMeasure`) and concrete Hilbert-space realization `isIndependentSpaceTimeWhiteNoisePair_canonical` (`exists_independentWhiteNoisePair_nontrivial`) built on `gaussianProcessLaw`.

2. **`Papers/arxiv-2106.11619/SeriesIdentities.lean`** (Sections IV–V: Eqs. `COM50`, `COM100`–`COM110`, `COM130`, `L60`–`L100`):
   - Real hyperbolic-cotangent Mittag-Leffler series `hasSum_one_div_sq_add_sq` and `hasSum_inv_two_sq_add_two_sq_sub_one`.
   - Telescoping odd-square and mode-difference identities `hasSum_inv_four_sq_sub_odd_sq`, `hasSum_inv_four_sq_sub_one`, `hasSum_inv_four_add_sq_add_sub_sq`, and `hasSum_mul_inv_four_add_sq_sub_sub_sq`.
   - Exact inner $m$-sum evaluations `hasSum_comTerm`, `hasSum_radiusBranching`, `hasSum_radiusDiffusion`, and `hasSum_radiusBranching_eq_radiusDiffusion`.

3. **`Papers/arxiv-2106.11619/ModeKernels.lean`** (Sections III–V: Eqs. `LIN70`, `LIN110`, `LIN160`–`LIN170`, `COM30`, `COM40`–`COM50`, `L40`, `L60`–`L80`):
   - Causal exponential memory kernel `expPastKernel` and $L^2(\mathbb{R})$ inner product `integral_expPastKernel_mul`.
   - $L^2(\mathbb{R}^2)$ white-noise test kernels `densityBranchKernel`, `densityDiffKernel`, `comBranchKernel`, `comDiffKernel`, `radiusBranchKernel`, and `radiusDiffKernel` (`*_memLp_two`, `two_mul_densityBranchKernel_steadyRadius`, `two_mul_densityDiffKernel_steadyRadius`).
   - Exact spatial trigonometric inner products (`integral_mul_sin_two_mul_eq`, `integral_cos_mul_cos_two_mul`, `integral_cos_mul_cos_mul_cos`, `integral_cos_mul_sin_mul_sin`) and space-time covariance overlaps (`integral_comKernel_sum_spaceTime`, `integral_radiusBranchKernel_mul_spaceTime`, `integral_radiusDiffKernel_mul_spaceTime`).

4. **`Papers/arxiv-2106.11619/LinearizedSolution.lean`** (Sections IV–V: Eqs. `COM10`–`COM50`, `L30`–`L80`):
   - Stochastic mode amplitudes and partial sums `comMode`, `comPartialSum`, `radiusBranchMode`, `radiusDiffMode`, `radiusMode`, `radiusBranchPartialSum`, `radiusDiffPartialSum`, `radiusPartialSum`.
   - Mean-square convergence of `comPartialSum` to `comProcess` (`tendsto_comPartialSum_L2`, `comProcess_integral_eq_zero`) and exact double-series two-time covariance `covariance_comProcess_eq` (Eqs. `COM20`, `COM40`, `COM50`).
   - Mode-truncated radius covariances `covariance_radiusBranchPartialSum_eq`, `covariance_radiusDiffPartialSum_eq`, `covariance_radiusPartialSum_eq_add`, and convergence as $K \to \infty$ for $\tau \ne 0$ (`tendsto_covariance_radiusBranchPartialSum`, `tendsto_covariance_radiusDiffPartialSum`).

5. **`Papers/arxiv-2106.11619/CenterOfMass.lean`** (Section IV: Eqs. `COM55`, `COM60`, `COM100`–`COM130`, Fig. 1):
   - Single-mode COM covariance `comCovariance`, positivity `comCoeff_pos`, $O(n^{-4})$ decay `comCoeff_le_inv_pow_four`, two-time covariance identity `covariance_comProcess_eq_comCovariance` (`COM100`), and stationary variance `variance_comProcess_eq` (`COM55`).
   - Certified numerical bounds `comCoeff_one_bounds` ($0.61321 < r_1^{(X)} < 0.61322$, Eq. `COM130`) and `comVariance_const_bounds` ($0.6346 < \sum_{n=1}^\infty r_n^{(X)} < 0.6347$, Eq. `COM60`).
   - Long-time exponential decay `tendsto_comCovariance_mul_exp_three` (`COM120`) and exact small-$\tau$ slope $-\pi^2 / 4$ (`hasSum_eigenvalue_mul_comCoeff`, `hasDerivWithinAt_comCovariance_zero_right`, `pi_sq_div_four_bounds`, Fig. 1 caption).

6. **`Papers/arxiv-2106.11619/SwarmRadius.lean`** (Section V: Eqs. `L30`–`L140`):
   - Zero-mean property `radiusMode_integral_eq_zero` and stationary expectation `stationary_radiusPartialSum_integral` (line 334).
   - Equipartition `radiusBranchCovariance_eq_radiusDiffusionCovariance` ($g_\ell^{(b)}(\tau) = g_\ell^{(d)}(\tau)$, Eq. `L90`), convergence `tendsto_cov_radiusPartialSum` (`L95`), and long-time decay `tendsto_radiusCovariance_mul_exp_three` (line 381).
   - Non-asymptotic bounds `one_div_mul_lt_radiusCoeff` and `radiusCoeff_le_add_cube`, large-$n$ limit `tendsto_nat_mul_radiusCoeff` ($n r_n^{(\ell)} \to 1 / 32$, Eq. `L110`), and ultraviolet divergence at $\tau = 0$ `not_summable_radiusCoeff` (`radiusCoeff_partialSum_bounds`, line 387).
   - Continuum upper incomplete Gamma integral approximation `radiusIntegralApprox` (`integral_Ioi_one_div_mul_exp_eq_radiusIntegralApprox`, `radiusCovariance_sub_integralApprox_bounds`, Eq. `L120`), $1/f$-noise logarithmic scaling `abs_mul_radiusCovariance_sub_log_le` and `radiusCovariance_isEquivalent_log` (Eq. `L130`), and microscopic cutoff $\tau = 1/N$ scaling `tendsto_radiusVarianceCutoff` (Eq. `L140`).

7. **`Papers/arxiv-2106.11619/ErrataCounterexamples.lean`**:
   - Compiling counterexample `fig1_caption_prefactor_counterexample` for the Figure 1 caption prefactor omission documented in `## Formalization Notes`, together with the sign-factor consistency check `eq_L40_sign_factor_counterexample` for Eqs. `L40`/`L80`.

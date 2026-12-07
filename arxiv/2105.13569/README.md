# Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of Sea Ice Floes

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Nan Chen, Quanling Deng, and Samuel N.
Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of
Sea Ice Floes*, `arXiv:2105.13569` (staged 2021 preprint source).

## Source & Attribution

* **Title**: *Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of
  Sea Ice Floes*
* **Authors**: Nan Chen, Quanling Deng, and Samuel N. Stechmann
* **Copyright**: Copyright © 2021 Nan Chen, Quanling Deng, and Samuel N. Stechmann (retained under
  the source license)
* **Source**: https://arxiv.org/abs/2105.13569 (`arXiv:2105.13569v3`, 2021-05-27 preprint staged in
  `superfloe_arXiv.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed https://creativecommons.org/licenses/by/4.0/, legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original paper is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set out in Section 5 of the CC BY 4.0 Legal Code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2105_13569/*.lean`)
  together with `README.md` constitute an AI-generated mathematical formalization adapted from
  the source preprint. Mathematical models, algorithms, conservation laws, statistical identities,
  and statement discrepancies have been translated and verified in Lean 4. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies all analytical equations, physical conservation constraints,
coarsening and noise-inflation algorithms, moment/kurtosis amplification theorems, and Ensemble
Adjustment Kalman Filter (EAKF) update identities across Sections 2–5 and Appendix A in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), importing zero `megatheorem`s
and zero unproven conjecture hypotheses:

* **Shared carriers & physical parameters** (`Defs.lean`): cylindrical floe (`CylindricalFloe`),
  planar kinematic state (`FloeState`), pairwise contact parameters (`FloeContactParams`),
  Fourier ocean mode (`OceanModeSpec`), bundled particle (`FloeParticle`), augmented coupled state
  (`DEMSystemState`), satellite partial observation (`FloePartialObs`), admissibility classes, and
  Table 1 / Table 2 parameters.
* **Discrete Element Method (DEM) sea-ice geometry & distributions** (`FloeGeometry.lean`):
  cylindrical floe geometry ($m^l = \rho_{\mathrm{ice}} \pi (r^l)^2 h^l$, $I^l = m^l (r^l)^2$),
  Pareto and Table 2 truncated $[1, 10]\,\mathrm{km}$ bounded-Pareto (`boundedParetoMeasure`)
  floe-size and Gamma floe-thickness probability measures and moments, and collection-level
  physical aggregates.
* **Stochastic Fourier ocean spectrum** (`OceanSpectrum.lean`): complex Ornstein–Uhlenbeck modal
  dynamics, Table 2 time-periodic deterministic forcing (`table2PeriodicForcing`), $2 \times 2$ real
  Lyapunov uniqueness and Duhamel convergence, and exact exponential-sampling and Euler–Maruyama
  modal variance bridges with rotating stability thresholds.
* **Periodic ocean velocity field & spectral calculus** (`OceanField.lean`): doubly periodic
  inverse Fourier velocity reconstruction $\mathbf{u}_o(\mathbf{x}) = \mathbf{G}(\mathbf{x})
  \hat{\mathbf{u}}_o$, exact spatial Fréchet differentiation, divergence and planar vorticity
  identities, geophysically balanced (GB) incompressibility (`gbOceanMode`, `unitGbOceanMode`),
  Rossby-scaled shallow-water inertia-gravity modes (`gravityOceanMode`), weighted vs. unit-norm
  spectral energy (`totalWeightedModalEnergy`), and exact spectral energy ratios ($16/9$ in
  Section 4; $1000/81$ in Section 5.2.2).
* **Pairwise contact mechanics** (`ContactDynamics.lean`): two-circle intersection chord length
  $c^{lj}$, Hookean normal contact force, relative tangential slip velocity and Coulomb friction
  clamping $|\mathbf{f}_{\mathbf{t}}^{lj}| \le \mu^{lj}|\mathbf{f}_{\mathbf{n}}^{lj}|$, Newton's
  third law, Galilean boost invariance, and nonpositive tangential contact power.
* **Coupled DEM dynamics** (`CoupledDEM.lean`): collection-level contact forces/torques,
  instantaneous linear momentum conservation across collisions, quadratic ocean drag and vorticity
  torque, continuous-time ODE trajectories (`IsFloeOceanTrajectoryOn`) with both comoving and
  colliding nonzero-contact witnesses (`exists_colliding_dem_trajectory_witness`) on the $50\,\mathrm{km}$
  ($50000\,\mathrm{m}$) domain, and explicit Euler–Maruyama stepping (`stepFloeStateEuler`,
  `stepDEMSystemEuler`).
* **Superfloe cluster merging & conservation** (`SuperfloeMerging.lean`): cluster merging
  formulas, exact preservation of total mass, concentration, linear momentum, and spin angular
  momentum, convex-hull thickness preservation $[h_{\min}, h_{\max}]$, and translational and
  rotational kinetic energy Jensen dissipation.
* **Physics-constrained superfloe algorithm** (`PeriodicTorusDistance.lean`, `FloeSelection.lean`,
  `SuperfloeAlgorithm.lean`, `SuperfloeParameterization.lean`): 9-shift periodic torus distance
  (`periodicTorusDist`, bridged to `EuclideanGeometry.PeriodicTorus` via `torusFloePos` /
  `torusFloeDist`), pairwise merging (`mergeTwoFloes`), selection primitives, and executable
  Algorithm 1 (`runSuperfloeAlg`) with termination, exact mass accounting under isolated-floe
  deletion (`allowDelete = true`), next-smallest search fallback (`mergeNextNonIsolated`) and
  exact four-invariant conservation without deletion (`allowDelete = false`), and Table 1 Row 1
  verification.
* **Short- and long-range uncertainty quantification** (`UncertaintyQuantification.lean`):
  ensemble forecast variance decomposition, 1-step Euler–Maruyama dynamic ensemble spread
  underestimation (`oneStep_bareTruncation_spread_lt_of_subgrid_forcing`), bare-truncation bias,
  measure-theoretic (reusing `ProbabilityTheory.excessKurtosis`) and finite-sample excess
  kurtosis amplification explaining why centered Gaussian/mesokurtic velocities $V$ combined with
  non-constant floe masses/inertias $M$ produce strictly leptokurtic ($0 < \gamma_2$) fat-tailed
  momentum distributions $P = M V$, and subgrid contact force/torque bounds.
* **Superfloe-based lag-$M$ noise inflation** (`NoiseInflation.lean`): lag-$M$ difference
  standard deviation inflation (Algorithm 2, both population `laggedNoiseInflation` and
  Bessel-corrected `laggedNoiseInflationBessel` via `unbiasedSampleStdDev`), noise-inflated
  Euler–Maruyama stepping (`stepInflatedFloeEuler`), coordinate equivalence (`demStateEquiv` between
  `DEMSystemState` and $\mathbb{R}^{6 L_t + 2 K_o}$), and partial trajectory observation operator
  (`partialFloeObsOp`).
* **EAKF data assimilation & skill scores** (`DataAssimilation.lean`): Anderson (2001)
  scalar-observation EAKF ensemble update (`besselEnsembleVar := unbiasedSampleVariance`) proving
  exact Kalman posterior mean and Bessel-corrected covariance optimality bridged directly to
  `ProbabilityTheory.kalmanMeasUpdateCov`, `kalmanGainWeight` monotonicity and
  `ProbabilityTheory.inflateEnsemble` spread-restoration bridge, zero-spread filter collapse vs.
  cross-covariance unobserved ocean recovery, and RMSE / Pattern Correlation Coefficient (PCC)
  skill scores.

**Scope note**: Empirical Monte Carlo trajectory plots, kernel-density histograms, and CPU
wall-clock timing curves over 120-day numerical runs (Figures 3–13) are simulation outputs rather
than analytical theorems; their governing discrete/continuous equations, parameter regimes, and
statistical mechanisms are formalized here. Global existence and uniqueness of continuous-time
stochastic trajectories across nonsmooth grazing-collision boundaries are not claimed; continuous
trajectories are formulated via `IsFloeOceanTrajectoryOn` alongside explicit Euler–Maruyama time
discretization (`stepFloeStateEuler`, `stepInflatedFloeEuler`).

## Section-to-Module Mapping

| Paper section | Source references (`superfloe_arXiv.tex`) | Lean 4 module |
| :--- | :--- | :--- |
| §2–5, Tables 1–2 shared carriers | Tables 1–2 | `Papers/arxiv_2105_13569/Defs.lean` |
| §2.2 Floe geometry & size/thickness laws | Eqs. (2.1)–(2.2), Table 2 | `Papers/arxiv_2105_13569/FloeGeometry.lean` |
| §2.3, §4 Complex OU ocean spectrum | Eqs. (2.9)–(2.10) | `Papers/arxiv_2105_13569/OceanSpectrum.lean` |
| §2.3–2.4, §4, §5.2.2 Ocean velocity field & energy | Eqs. (2.11), (2.12e) | `Papers/arxiv_2105_13569/OceanField.lean` |
| §2.3 Pairwise contact mechanics | Eq. (2.5) | `Papers/arxiv_2105_13569/ContactDynamics.lean` |
| §2.3–2.4, §4.2(b) Coupled DEM ODEs & Euler step | Eqs. (2.3)–(2.8), (2.12a)–(2.12d) | `Papers/arxiv_2105_13569/CoupledDEM.lean` |
| §3.1–3.2 Cluster merging & conservation | Eqs. (3.1)–(3.7) | `Papers/arxiv_2105_13569/SuperfloeMerging.lean` |
| §3.2 Periodic torus wrap-around distance | §3.2, Algorithm 1 | `Papers/arxiv_2105_13569/PeriodicTorusDistance.lean` |
| §3.2 Selection & pairwise merging | §3.2, Algorithm 1 | `Papers/arxiv_2105_13569/FloeSelection.lean` |
| §3.2 Coarsening algorithm loop | §3.2, Algorithm 1 | `Papers/arxiv_2105_13569/SuperfloeAlgorithm.lean` |
| §3.2–3.3 Algorithm 1 & Table 1 witnesses | Algorithm 1, Table 1 | `Papers/arxiv_2105_13569/SuperfloeParameterization.lean` |
| §4 Short- & long-term uncertainty quantification | §4, Eq. (4.1) | `Papers/arxiv_2105_13569/UncertaintyQuantification.lean` |
| §5.1 & App. A Lag-$M$ inflation & observation op | §5.1, Algorithm 2 | `Papers/arxiv_2105_13569/NoiseInflation.lean` |
| §5.1–5.2 Anderson (2001) EAKF & RMSE/PCC | Eq. (5.1) | `Papers/arxiv_2105_13569/DataAssimilation.lean` |

## Formalization Notes

All statements in `superfloe_arXiv.tex` (`arXiv:2105.13569`) were
checked line-by-line against the formalized definitions and theorems. Four minor typographical or
rounding discrepancies in the source preprint are documented with machine-checked counterexamples
and sharp repairs:

1. **Superfloe thickness formula Eq. (3.4) (`superfloe_arXiv.tex:391`, `arXiv:2105.13569`)**:
   Section 2.2 (line 232) defines cylindrical floe mass as $m^l = \rho_{\mathrm{ice}} \pi (r^l)^2
   h^l$, and Section 3.2 imposes mass conservation $\tilde{m}^k = \sum_{j=1}^J m^j$ (Eq. (3.2),
   line 382) and concentration conservation $\tilde{r}^k = \sqrt{\sum_{j=1}^J (r^j)^2}$
   (Eq. (3.3), line 387). Line 391 prints $\tilde{h}^k = \tilde{m}^k / (\rho_{\mathrm{ice}}
   \pi^2 (\tilde{r}^k)^2)$ with $\pi^2$ in the denominator instead of $\pi$, which yields cylindrical
   mass $\tilde{m}^k / \pi \ne \tilde{m}^k$ and shrinks uniform-thickness clusters from $h_0$ to
   $h_0 / \pi$.
   - *Counterexamples*: `Papers.arxiv_2105_13569.literalSuperfloeThickness_mass_ne`,
     `Papers.arxiv_2105_13569.literalSuperfloeThickness_sampleTwoFloe_ne`, and
     `Papers.arxiv_2105_13569.literalSuperfloeThickness_uniform_lt` (`SuperfloeMerging.lean`).
   - *Repair*: `Papers.arxiv_2105_13569.superfloeThickness` divides by $\rho_{\mathrm{ice}} \pi
     (\tilde{r}^k)^2$, restoring exact cylindrical mass conservation
     (`Papers.arxiv_2105_13569.mergeFloeGeom_mass_eq`) and convex-hull thickness preservation
     (`Papers.arxiv_2105_13569.superfloeThickness_mem_Icc`).

2. **Ascending vs. descending radius-sort wording in Section 3.1 (`superfloe_arXiv.tex:366`,
   `arXiv:2105.13569`)**:
   Line 366 writes that the $L$ floes are sorted in *ascending* order by radius and the first $L_0$
   large-scale floes are retained, whereas ascending order places the smallest radii in the first
   $L_0$ slots; Algorithm 1 (line 417) instead specifies *descending* order.
   - *Counterexamples*: `Papers.arxiv_2105_13569.ascending_first_slice_not_largest` and
     `Papers.arxiv_2105_13569.ascending_sampleTwoFloe_retains_smaller` (`SuperfloeMerging.lean`).
   - *Repair*: `Papers.arxiv_2105_13569.descending_first_slice_ge` (`SuperfloeMerging.lean`) and
     `Papers.arxiv_2105_13569.runSuperfloeAlg` (`SuperfloeAlgorithm.lean`) sort in
     descending (`Antitone`) radius order.

3. **Observational step-size conversion in Table 2 (`superfloe_arXiv.tex:836,841`,
   `arXiv:2105.13569`)**:
   Table 2 lists $\Delta t = 25\,\mathrm{s}$ (line 836) and observational step size $100 \Delta t
   \approx 1.4\,\mathrm{h}$ (line 841; cf. Section 5.2.1, line 678), whereas $100 \times
   25\,\mathrm{s} = 2500\,\mathrm{s} = \frac{25}{36}\,\mathrm{h} \approx 0.694\,\mathrm{h} \ne
   1.4\,\mathrm{h}$ ($1.4\,\mathrm{h} = 5040\,\mathrm{s}$ corresponds to $\lfloor 5040 / 25 \rfloor =
   201$ integration steps, or $100 \Delta t$ at $\Delta t \approx 50.4\,\mathrm{s}$).
   - *Verification & repair*: `Papers.arxiv_2105_13569.table2_obsStep_discrepancy` and
     parametric `Papers.arxiv_2105_13569.obsStepLag` /
     `Papers.arxiv_2105_13569.laggedNoiseInflation` (`NoiseInflation.lean`).

4. **Rounded Gamma thickness density normalization in Table 2 (`superfloe_arXiv.tex:845`,
   `arXiv:2105.13569`)**:
   At the Section 4 parameters $k = 2, \theta = 1.3$ (line 526), the exact Gamma density on
   $[0, \infty)$ is $\frac{100}{169} h e^{-\frac{10}{13} h}$, whereas Table 2 (line 845) prints
   the two-digit decimal rounding $0.59 h e^{-0.77 h}$, whose integral over $(0, \infty)$ is
   $5900 / 5929 \ne 1$.
   - *Verification & repair*: `Papers.arxiv_2105_13569.table2_roundedThickness_integral_eq` and
     `Papers.arxiv_2105_13569.table2_roundedThickness_integral_ne_one` alongside the exact
     normalized `gammaMeasure 2 (13 / 10)⁻¹` (`floeThicknessPdf_paperParams_eq`,
     `isProbabilityMeasure_floeThicknessMeasure` in `FloeGeometry.lean`).

5. **Minor notation and parameter conventions**:
   - Eq. (2.1) (lines 245–246) prints exponent $a$ alongside prose $\alpha$ and calls
     $r$ diameter rather than radius; `Papers.arxiv_2105_13569.floeSize_diameter_to_radius_scaling`
     records the exact Pareto scale equivariance under $r = D / 2$. Table 2 (lines 844, 846) writes
     $p(r) = 1.5 / r^2$ alongside $r \in [1\,\mathrm{km}, 10\,\mathrm{km}]$, whose integral over
     $(1, 10]$ is $27 / 20 \ne 1$ (`table2_unnormalizedPareto_integral_eq`), whereas the normalized
     truncated density `boundedParetoPDFReal 1 10 1 r` equals $(10 / 9) / r^2$
     (`table2_boundedParetoPDFReal_eq`, `isProbabilityMeasure_boundedFloeSizeMeasure_table2`).
   - Eq. (2.12d) (line 324) omits $\cdot \hat{\mathbf{z}}$ on the ocean torque term (written
     explicitly in Eq. (2.8), line 293); `IsFloeOceanTrajectoryOn` uses the scalar
     $\hat{\mathbf{z}}$-component `oceanDragTorque`.
   - Eq. (5.1) (line 669) writes $\hat{\xi}_j$ in place of $\tilde{\xi}_j$ and places a $j$
     subscript on the sample means; `Papers.arxiv_2105_13569.daPCC` uses the sample means over
     the evaluation index.
   - Table 2 reuses symbol $\rho_o$ for both sea-ice density ($900\,\mathrm{kg}/\mathrm{m}^3$, line
     843) and seawater density ($10^3\,\mathrm{kg}/\mathrm{m}^3$, line 855), separated in Lean as
     `table2IceDensity` and `table2SeawaterDensity` (`table2IceDensity_ne_seawaterDensity`).
   - Section 4 (line 526) specifies zero deterministic ocean forcing, $\phi_{\mathbf{k},0} = 0$ for
     GB modes, and $\phi_{\mathbf{k},\pm} = \pm \mathrm{Ro}^{-1} \sqrt{1 + |\mathbf{k}|^2}$ at
     $\mathrm{Ro} = 0.1$ for gravity modes (with shallow-water gravity eigenvector frequency
     $\mathrm{Ro} \cdot |\phi_{\mathbf{k},\pm}| = \sqrt{1 + |\mathbf{k}|^2}$), whereas Table 2
     (lines 859–860) lists $d_{\mathbf{k},\zeta} = \phi_{\mathbf{k},\zeta} = 0.5$ and
     $f_{\mathbf{k},\zeta} = 0.1 \exp(i 2\pi / 14\, t)$ for GB modes; `gbOceanMode`,
     `unitGbOceanMode`, and `gravityOceanMode` follow Section 4's dispersion setup, and
     `table2PeriodicForcing` captures Table 2's periodic GB forcing.

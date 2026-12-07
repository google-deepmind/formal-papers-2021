# Smooth Implicit Hybrid Upwinding for Compositional Multiphase Flow in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Sebastian B. M. Bosma, François P. Hamon, Brad T. Mallison, and Hamdi A. Tchelepi**,
> *Smooth Implicit Hybrid Upwinding for Compositional Multiphase Flow in Porous Media*,
> `arXiv:2106.03317v1` (Computer Methods in Applied Mechanics and Engineering,
> DOI `10.1016/j.cma.2021.114288`).

## Source & Attribution

- **Title**: *Smooth Implicit Hybrid Upwinding for Compositional Multiphase Flow in Porous Media*
- **Author(s)**: Sebastian B. M. Bosma, Francois P. Hamon, Brad T. Mallison, Hamdi A. Tchelepi
- **Copyright**: Copyright © 2021 Sebastian B. M. Bosma, Francois P. Hamon, Brad T. Mallison, Hamdi A. Tchelepi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03317 (`arXiv:2106.03317v1`); DOI: https://doi.org/10.1016/j.cma.2021.114288; arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, finite-volume discretizations, conservation laws, upwinding identities,
regularity and kink comparisons, continuous Newton trajectories, and pressure-monotonicity proofs in
Sections 2–5 and Appendices A–B of `arXiv:2106.03317v1` are formalized inside
`namespace Papers.arxiv_2106_03317` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no open conjecture assumptions.

- **Formalized in full (Sections 2–5, Appendix A, Appendix B)**:
  continuous compositional and total mass conservation PDEs, isotropic and tensor Darcy's law,
  Brooks–Corey relative permeability and capillary constitutive laws, backward-Euler finite-volume
  mass balance, saturation-weighted interface density, Standard Darcy, Total Velocity (`TV`), and
  Total Mass Flux (`TM`) formulations, Modified Appleyard saturation chopping, Phase Potential
  Upwinding (`PPU`), phase-based Weighted Averaging (`WA`) and Appendix A's pressure-monotonicity
  proof, Hybrid Upwinding (`HU`) and Brenier–Jaffré / Moncorgé Phase Upwinding (`PU`) including
  `PPU-PU = PPU` equivalence, coupled `WA-HU TV` and `WA-HU TM` discretizations, derivative kink vs.
  $C^\infty$ smoothness analysis, capillary-flip $C^1$ regularity in `TV` vs. density/composition
  kinks, one-cell gravity-segregation volume balance ($u_t = 0$) vs. mass balance ($f_t \ne 0$),
  continuous Newton (Davidenko) exponential residual decay, and the Section 5 one-cell water–gas
  benchmark.
- **Empirical benchmark sections (Sections 6–7)**:
  Section 6 reports empirical cumulative Newton-iteration benchmarks executed in MRST and an
  in-house reservoir simulator across six numerical test suites (1D gravity segregation, 2D tilted
  box, three-phase barriers, miscible $\mathrm{CO}_2$ plume with CoolProp tables, fractured
  reservoir with Peng–Robinson EoS, and SPE10 WAG), and Section 7 summarizes empirical conclusions
  and linear-system assembly runtime overhead. Because Sections 6–7 contain empirical simulation
  measurements rather than mathematical propositions, they are not formalized as theorems (while the
  concrete two-phase and three-phase physical setups are instantiated as non-vacuity witnesses).

## Formalization Notes

All core analytical claims of `arXiv:2106.03317v1`—including continuous and discrete compositional
mass conservation, `PPU-PPU = PPU` and `PPU-PU = PPU` equivalence, total-velocity and total-mass
redistribution under Hybrid Upwinding, pressure monotonicity of Weighted Averaging (Appendix A),
and the smoothness and residual-space comparisons of Section 5—hold as stated. Four minor
typographical or prose discrepancies in the compiled LaTeX source of `arXiv:2106.03317v1` were
identified and verified under standard Lean axioms with concrete counterexamples and repaired
statements on physical carriers satisfying the standing assumptions of the paper:

1. **Appendix B Brooks–Corey capillary exponent vs. table data**
   (`99Capillary.tex`, line 42 vs. Table `\ref{tab:capData}`,
   lines 58–71, `arXiv:2106.03317v1`):
   Line 42 writes $P_{\mathrm{cap}} = 5\mathrm{e}4\,(1 / S_{\mathrm{wet}})^4$, whereas the ten
   tabulated values in Table `\ref{tab:capData}` (`0.05 -> 1.057e5`, `0.25 -> 7.071e4`, …,
   `0.95 -> 5.064e4`) correspond to pore-size exponent $1 / 4$, namely
   $P_{\mathrm{cap}} = 5\mathrm{e}4\,(1 / S_{\mathrm{wet}})^{1/4}$. At $S_{\mathrm{wet}} = 0.25$,
   the printed exponent $4$ evaluates to $12{,}800{,}000 \ne 70{,}710$, while exponent $1 / 4$
   gives $50000 \cdot 4^{1/4} \approx 70{,}710.68$.
   Counterexample and repaired law in `Papers/arxiv_2106_03317/GoverningEquations.lean`:
   `Papers.arxiv_2106_03317.sec5CapillaryPrinted_quarter_eq`,
   `Papers.arxiv_2106_03317.sec5CapillaryPrinted_quarter_ne`,
   `Papers.arxiv_2106_03317.sec5CapillaryTableLaw`, and
   `Papers.arxiv_2106_03317.sec5CapillaryTableLaw_quarter_bounds`.
2. **Section 4.1.2 mobility vs. mass-mobility prefactor in $\mathrm{bend}^{AA}_\ell$ and
   $\mathrm{kink}^{PPU}_\ell$**
   (`4FluidPropertyTreatment.tex`, lines 82, 87, and 91,
   `arXiv:2106.03317v1`):
   Under Section 2's definition $\lambda_\ell = k_{r,\ell} / \mu_\ell$
   (`2GoverningEquations.tex`, line 13), differentiating and taking variations with respect to
   $S_\ell$ yields prefactor $1 / \mu_\ell$, whereas lines 82 and 87 display prefactor
   $\rho_\ell / \mu_\ell$ (corresponding to mass mobility
   $\Lambda_\ell = \rho_\ell \lambda_\ell$, `3NumericalDiscretization.tex`, line 91). On the
   Section 5 water phase ($\rho_w = 6$, $\mu_w = 1$, $k_{r,w}(S) = S^2$),
   $\max_{S \in [0, 1]} |\lambda_w''(S)| = 2 \ne 12 = (\rho_w / \mu_w) \max_{S \in [0, 1]} |k_{r,w}''(S)|$.
   In both formulations the constant prefactor cancels in the ratio $\gamma_\ell$ (line 91), so the
   WA scheme and all downstream results are unaffected.
   Counterexample and repaired identities in `Papers/arxiv_2106_03317/WeightedAveraging.lean`:
   `Papers.arxiv_2106_03317.sec5_mobilityBendAA_phaseMobility_ne_printed`,
   `Papers.arxiv_2106_03317.mobilityBendAA_phaseMobility`,
   `Papers.arxiv_2106_03317.mobilityKinkPPU_phaseMobility`,
   `Papers.arxiv_2106_03317.mobilityBendAA_massMobility`,
   `Papers.arxiv_2106_03317.mobilityKinkPPU_massMobility`,
   `Papers.arxiv_2106_03317.waScalingGamma_eq_ratio_phaseMobility`, and
   `Papers.arxiv_2106_03317.waScalingGamma_eq_ratio_massMobility`.
3. **Section 4.1.2 upwind-dominance inequality at the arithmetic-averaging boundary
   $\gamma_\ell = 0$**
   (`4FluidPropertyTreatment.tex`, lines 96–102,
   `arXiv:2106.03317v1`):
   Lines 98–99 display strict $\beta_{\ell,ij} < 0.5$ for $\Delta \Phi_{\ell,ij} < 0$ and line 102
   equates this with $\gamma_\ell \ge 0$, whereas at $\gamma_\ell = 0$ (`\eqref{eq:beta}`) one has
   $\beta_{\ell,ij} = 0.5$ identically. Weak downwind inequality ($\beta_{\ell,ij} \le 0.5$ for
   $\Delta \Phi_{\ell,ij} \le 0$) is equivalent to $\gamma_\ell \ge 0$, while strict inequality
   ($\beta_{\ell,ij} < 0.5$ for $\Delta \Phi_{\ell,ij} < 0$) is equivalent to $\gamma_\ell > 0$.
   Counterexample and sharp equivalences in `Papers/arxiv_2106_03317/WeightedAveraging.lean`:
   `Papers.arxiv_2106_03317.not_waWeight_lt_half_at_zero_gamma`,
   `Papers.arxiv_2106_03317.waWeight_weak_upwind_iff`, and
   `Papers.arxiv_2106_03317.waWeight_strict_upwind_iff`.
4. **Section 4.2.1 two-phase water–gas capillary upwinding prose**
   (`4FluidPropertyTreatment.tex`, line 142 vs. line 140 and
   `\eqref{eq:gravityUpwindingParameter}`, lines 121–138, `arXiv:2106.03317v1`):
   Line 140 states that capillary mobilities are chosen toward the higher saturation for the least
   wetting phases, whereas line 142 writes that two-phase capillary gas mobility is upwinded to the
   cell with lower gas saturation. Under the standing capillary convention
   ($p_{\mathrm{cap},g} = 0$ and strictly decreasing $p_{\mathrm{cap},w}(S_w)$,
   `2GoverningEquations.tex`, lines 23–25), $S_{g,i} < S_{g,j}$ implies
   $\Delta p_{\mathrm{cap},w} < 0$ and $\omega_g^C < 0$ for mobile water, selecting cell $j$
   (*higher* gas saturation, confirming line 140 and `\eqref{eq:gravityUpwindingParameter}`).
   Counterexample and general theorem in `Papers/arxiv_2106_03317/HybridUpwinding.lean`:
   `Papers.arxiv_2106_03317.huCapillaryMobility_water_gas_counterexample` and
   `Papers.arxiv_2106_03317.huCapillaryMobility_water_gas`.

## Section-to-Module Mapping

| Paper section (`arXiv:2106.03317v1`) | Lean module | Key formalized contents (`Papers.arxiv_2106_03317`) |
| :--- | :--- | :--- |
| §2 Governing Equations (`2GoverningEquations.tex`), §3.3 continuous PDE (`3NumericalDiscretization.tex`), §4.1.2 Brooks–Corey curvature, Appendix B (`99Capillary.tex`) | `Papers/arxiv_2106_03317/GoverningEquations.lean` | `phaseMobility`, `massMobility`, `IsSaturationClosure`, `IsCompositionClosure`, `darcyVelocity`, `tensorDarcyVelocity`, `IsCompositionalMassConservationOn`, `IsTotalMassConservationOn`, `IsCompositionalMassConservationOn.isTotalMassConservationOn`, `brooksCoreyRelPerm`, `brooksCoreyRelPermReal`, `sSup_abs_deriv_deriv_brooksCoreyRelPerm`, `brooksCoreyCapillary`, `sec5CapillarySpline`, `contDiff_two_sec5CapillarySpline`, `sec5CapillarySpline_node`, `tendsto_brooksCoreyCapillary_nhdsGT_zero`, `not_exists_contDiffOn_eqOn_brooksCoreyCapillary` |
| §3 Numerical Discretization (`3NumericalDiscretization.tex`), §4.1.1 PPU (`4FluidPropertyTreatment.tex`) | `Papers/arxiv_2106_03317/FluxFormulations.lean` | `discreteMassResidual`, `sum_accumulation_step_eq_sum_source`, `sum_components_sum_accumulation_step_eq_sum_source`, `satWeightedDensity`, `regSatWeightedDensity`, `ppuMobility`, `standardPhaseVelocity`, `totalVelocity`, `tvPhaseVelocity`, `sum_tvPhaseVelocity_eq_totalVelocity`, `sum_tvComponentFlux_eq_sum_phaseMassFlux`, `ppu_tvComponentFlux_eq_standardComponentFlux`, `discreteTotalMassFlux`, `tmPhaseMassFlux`, `sum_tmComponentFlux_eq_totalMassFlux`, `tmPhaseMassFlux_totalFlux_of_const_density`, `choppedSaturation` |
| §4.1.2 Weighted Averaging (`4FluidPropertyTreatment.tex`), Appendix A (`9ProofMonotonicity.tex`) | `Papers/arxiv_2106_03317/WeightedAveraging.lean` | `waMobility`, `refGravityDiff`, `refCapillaryDiff`, `waWeight`, `tendsto_waMobility_atTop_ppuMobility`, `waWeight_weak_upwind_iff`, `mobilityBendAA`, `mobilityKinkPPU`, `waScalingGamma`, `waScalingGamma_brooksCoreyRelPerm`, `waEffectiveWeight`, `waEffectiveWeight_mem_Ioo`, `waTotalVelocity`, `waTotalMassFlux`, `deriv_waTotalVelocity_single_nonneg`, `monotone_waTotalVelocity_coupled`, `strictMono_waTotalVelocity_coupled`, `hasDerivAt_waTotalMassFlux_coupled`, `monotone_waTotalMassFlux_coupled` |
| §4.2.1 Hybrid Upwinding, §4.2.2 Phase Upwinding (`4FluidPropertyTreatment.tex`) | `Papers/arxiv_2106_03317/HybridUpwinding.lean` | `potentialOrderParam`, `huViscousMobility`, `huGravityMobility`, `huCapillaryMobility`, `huGravityMobility_water_gas_of_dz_neg`, `huCapillaryMobility_water_gas`, `huTvPhaseVelocity`, `huTmPhaseMassFlux`, `huTvComponentFlux`, `huTmComponentFlux`, `sum_huTvPhaseVelocity_eq_ut`, `sum_huTvComponentFlux_eq_sum_phaseMassFlux`, `sum_huTmComponentFlux_eq_ft`, `puParam`, `puMobility`, `ppu_pu_tvPhaseVelocity_eq_standardPhaseVelocity`, `ppu_pu_tmPhaseMassFlux_eq_standard` |
| §4 Coupled Schemes (Table 1), §5 Discrete Residual Analysis (`5Analysis.tex`) | `Papers/arxiv_2106_03317/ResidualAnalysis.lean` | `wahuTvPhaseVelocity`, `wahuTvComponentFlux`, `wahuTmPhaseMassFlux`, `wahuTmComponentFlux`, `sum_wahuTvPhaseVelocity_eq_waTotalVelocity`, `sum_wahuTmComponentFlux_eq_waTotalMassFlux`, `not_differentiableAt_ppuPhaseVelocity`, `ppu_kink_vs_wa_smooth_coupled`, `hasDerivAt_twoPhase_huCapillaryTerm_at_eq`, `not_differentiableAt_twoPhase_huTmCapillaryTerm_at_eq`, `not_differentiableAt_upwindSelect_mul_of_ne`, `contDiffAt_sec5WaTotalVelocity_spline`, `twoPhase_incompressible_oneCell_tv_vs_tm_separation`, `IsContinuousNewtonPathOn.norm_residual_eq`, `curved_continuousNewtonPath_witness`, `sec5_oneCell_analysis_witness` |
| Umbrella export | `Papers/arxiv_2106_03317.lean` | Re-exports all five modules under `Papers.arxiv_2106_03317` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2106_03317'
```

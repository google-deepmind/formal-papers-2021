# Formalization of *State Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and Batteries* (`arXiv:2111.11617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *State Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and Batteries*
- **Author(s)**: Shumon Koga, Miroslav Krstic
- **Copyright**: Copyright © 2021 Shumon Koga, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11617 (`arXiv:2111.11617v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical models, PDE backstepping transformations, Lyapunov stability theorems, and mass-conservation results from Shumon Koga and Miroslav Krstic, *State Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and Batteries* (`arXiv:2111.11617v1`, pinned to version `v1`, 2021-11-22), in `namespace Papers.arxiv_2111_11617`.

- **Section 3.2 open problem (`root.tex:580`)**: In Section 3.2 (equations (72)–(75)), the source paper presents the single-boundary-measurement coupled PDE-ODE observer (measuring only wall temperature `T(0, t)` and estimating both `T̂` and `ŝ`) as an open stability design problem without theorem or proof. We formalize the coupled observer structure `IsSingleBoundaryStefanObserver`, prove consistency on any classical plant (`isSingleBoundaryStefanObserver_of_solution`), and provide a strictly moving-boundary traveling-wave witness (`exists_nontrivial_singleBoundaryStefanObserver`).
- **Numerical illustrations and concluding remarks**: Figures depicting open-loop/closed-loop numerical simulations of Stefan, Arctic sea-ice, and LFP battery state trajectories in `root.tex` are illustrative plots with no theorem statements; Table 3 LFP physical parameter values are used directly in the joint non-vacuity witnesses (`exists_nontrivial_battery_plant_and_observer`, `exists_nontrivial_isCoupledBatteryObserver`, `exists_nontrivial_neg_volAvg_discrepancy_witness`).
- **Verified source discrepancies**: Eight verified discrepancies in `arXiv:2111.11617v1` are documented under `## Formalization Notes` below and proved in [`Errata.lean`](Papers/arxiv_2111_11617/Errata.lean).

## Module Map

### `Papers/arxiv_2111_11617` Leaf Modules & Root Umbrella

- [`Papers/arxiv_2111_11617.lean`](Papers/arxiv_2111_11617/) — root umbrella re-exporting all 14 modules below.
- [`StefanSystem.lean`](Papers/arxiv_2111_11617/StefanSystem.lean) — Section 2: physical parameters (`stefanDiffusivity`, `stefanLatentCoeff`, `fourierHeatFlux`), PDE derivation from local energy balance (`stefan_pde_of_energy_conservation`), validity conditions (`SatisfiesTempValidity`, `SatisfiesInterfaceValidity`), `IsValidInitialData`, Lemma 1 (`lemma1_stefan_wellposedness`), and stationary/traveling-wave non-vacuity witnesses.
- [`StefanObserverModel.lean`](Papers/arxiv_2111_11617/StefanObserverModel.lean) — Sections 3.1.1–3.1.2 & 3.2: observer gains `stefanObserverGainP1` / `stefanObserverGainP2` (and prose variant `stefanObserverGainP1Prose`), fixed-domain kernels `fixedDomainKernelP` / `fixedDomainKernelQ`, target equivalence `fixedDomainTargetW_pde` (with eigenmode witness `exists_nontrivial_isFixedDomainStefanError`), `IsStefanObserver`, `IsStefanObserverError`, `isStefanObserverError_sub`, and Section 3.2 single-boundary observer `IsSingleBoundaryStefanObserver`.
- [`StefanBacksteppingTarget.lean`](Papers/arxiv_2111_11617/StefanBacksteppingTarget.lean) — Section 3.1.3 (Part 1): moving-boundary backstepping state `stefanTargetState`, spatial derivatives, perturbation kernel `stefanTargetKernelq`, exact Volterra inversion (`stefanTargetState_inv`), target PDE (`stefanTargetState_pde`), Schwarz mixed-derivative symmetry, boundary trace `w_t(s(t), t) = -s'(t) w_x(s(t), t)`, and exact time derivative of `(1/2) ∫_0^{s(t)} w_x² dx`.
- [`StefanObserverStability.lean`](Papers/arxiv_2111_11617/StefanObserverStability.lean) — Section 3.1.3 (Part 2): Lyapunov functionals `stefanTargetV1`, `stefanTargetV2`, `stefanTargetV`, `stefanErrorH1Norm`, and moving-boundary differential inequalities `stefanTargetV1_deriv_le` and `stefanTargetV2_deriv_le` using sharp Agmon/Young/Volterra bounds.
- [`StefanObserverTheorem.lean`](Papers/arxiv_2111_11617/StefanObserverTheorem.lean) — Section 3.1.3 (Part 3): total Lyapunov decay `stefanTargetV_deriv_le` / `stefanTargetV_exp_decay`, exact `H¹` norm equivalence `stefanTargetV_equiv_stefanErrorH1Norm`, Theorem 1 (`theorem1_stefan_observer_exp_stable`, `theorem1_stefan_observer_exp_stable_of_plant`), and stationary eigenmode witness `exists_nontrivial_stefan_plant_and_observer`.
- [`SeaIcePlantAndKernels.lean`](Papers/arxiv_2111_11617/SeaIcePlantAndKernels.lean) — Sections 4.1–4.4: MU71 full coupled snow/saline sea-ice model `IsSeaIceFullModel`, simplified plant reduction `isSeaIceSimplifiedPlant_of_fullModel`, Assumptions 2–3 (`IsBoundedIceThickness`, `IsBoundedIceVelocity`), gains `seaIceGainP1`–`seaIceGainP4` and `seaIceGainP4Exact`, `IsSeaIceObserver`, `IsSeaIceErrorSystem`, and `isSeaIceErrorSystem_sub`.
- [`SeaIceTargetSystem.lean`](Papers/arxiv_2111_11617/SeaIceTargetSystem.lean) — Section 4: sea-ice backstepping kernels `seaIceKernelR`, `seaIceKernelPhi`, `seaIceKernelQ`, `seaIceKernelPsi`, perturbation `seaIcePerturbationF` (exact vs. `seaIcePerturbationFLit`), Volterra invertibility, and moving-boundary target PDE-ODE equivalence.
- [`SeaIceObserverStability.lean`](Papers/arxiv_2111_11617/SeaIceObserverStability.lean) — Section 4: corrected Lyapunov functional `seaIceLyapunov` vs. `seaIceLyapunovLit`, exact boundary cancellation `hasDerivAt_seaIceLyapunov`, Theorem 2 (`theorem2_seaIce_observer_exp_stable`, `theorem2_seaIce_observer_exp_stable_exact`, `theorem2_seaIce_observer_exp_stable_of_plant`), and constant-thickness eigenmode witnesses.
- [`BatterySPMModel.lean`](Papers/arxiv_2111_11617/BatterySPMModel.lean) — Section 5.2: electrode fluxes, Butler-Volmer unique overpotential solvability, volumetric lithium averages, `IsSPMBatterySolution`, Lemma 2 (`lemma2_lithium_mass_conservation`), shrinking-core monotonicity, multi-phase interface balance, and Table 3 LFP witnesses.
- [`BatteryPositiveObserverModel.lean`](Papers/arxiv_2111_11617/BatteryPositiveObserverModel.lean) — Section 5.3.1: repaired exact gains `batteryGainP` / `batteryGainQ` vs. literal printed `batteryGainPLit` / `batteryGainQLit`, `IsBatteryPosPlant`, `IsBatteryPosObserver`, error reduction `isBatterySphericalError_sub`, and spherical-to-Cartesian change of variable `isBatteryCartesianError_of_spherical`.
- [`BatteryPositiveTarget.lean`](Papers/arxiv_2111_11617/BatteryPositiveTarget.lean) — Section 5.3.2 (Part 1): shifted Goursat kernels `batteryKernelP` / `batteryKernelQ`, gain-condition verification, Bessel `I₁`/`J₁` identities, Volterra invertibility (`batteryTargetW_inv`), and moving-boundary target PDE.
- [`BatteryObserverStability.lean`](Papers/arxiv_2111_11617/BatteryObserverStability.lean) — Section 5.3.2 (Part 2): Lyapunov functional `batteryLyapunovW`, exponential decay `batteryLyapunovW_exp_decay`, Theorem 3 (`theorem3_battery_observer_exp_stable`, `theorem3_battery_observer_exp_stable_of_plant`), and spherical eigenmode witnesses on Table 3 LFP parameters.
- [`BatteryNegativeObserver.lean`](Papers/arxiv_2111_11617/BatteryNegativeObserver.lean) — Section 5.3.3: coupled negative-electrode observer `IsCoupledBatteryObserver`, gains `negObserverGainQ` / `negObserverGainP`, observer mass conservation (`observer_lithium_mass_conservation`), positive-observer compatibility (`isBatteryPosObserver_of_coupled`), exponential negative-electrode volumetric-average convergence under `n_{Li}(0) = \hat{n}_{Li}(0)` (`volAvg_neg_exp_converge_of_equal_init`), and coupled Table 3 LFP witness.
- [`Errata.lean`](Papers/arxiv_2111_11617/Errata.lean) — standard-Lean-axiom proofs of counterexamples, disproofs, and joint witnesses for all eight verified discrepancies in `arXiv:2111.11617v1`.

### Reusable `PaperLib/` Foundations Added

- `PaperLib.Analysis.PDE.Backstepping.BesselKernel`: entire normalized Bessel functions `normalizedBesselI`, unified Goursat kernel `goursatKernel`, closed-form partial derivatives, Goursat PDE, exact Volterra resolvent, and Volterra operator inversion.
- `PaperLib.Analysis.PDE.Backstepping.EnergyEstimates`: 1D Cauchy-Schwarz, Young, sharp Agmon and Poincaré inequalities, moving-boundary Leibniz differentiation rules without `s'` continuity, moving-boundary Grönwall lemmas, and Volterra `L²` bounds.

## Formalization Notes

All counterexamples and witnesses listed below are formally verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2111_11617/Errata.lean) against `root.tex` (`arXiv:2111.11617v1`).

1. **Prose repeat of Stefan observer gain `p₁` (`root.tex:438`, `arXiv:2111.11617v1`)**:
   The prose repeat of `p₁(x, s)` prints `(x - s)` and denominator `z = √((λ/α)(s² - (x - s)²))` instead of `(s - x)` and `z²` (equivalently `z² = (λ/α)(s² - (x - s)²)`, cancelling `λ/α` from `λ²/α`).
   - *Resolution*: Repaired in `stefanObserverGainP1`; the Theorem 1 display equation (16) (`root.tex:364`) is exact (`stefanObserverGainP1_eq_besselI`). Discrepancy witnessed by `Papers.arxiv_2111_11617.stefanObserverGainP1Prose_ne_exact`.

2. **Printed `L²` Agmon inequality (`root.tex:525`, `arXiv:2111.11617v1`)**:
   In the Section 3.1.3 stability proof, `root.tex:525` states Agmon's inequality as `w(0, t)² ≤ 4 s_r ‖w‖²` without the spatial derivative `w_x`, whereas on `[0, 1]` with `s_r = 1` and `w(x) = (1 - x)²`, `w(0)² = 1 > 4/5 = 4 s_r ‖w‖²`.
   - *Resolution*: Disproved by `Papers.arxiv_2111_11617.printed_agmon_l2_counterexample`. Using the sharp 1D Agmon inequality `w(0, t)² ≤ s_r ‖w_x‖²` (`PDE.Backstepping.agmon_left_end_of_right_zero`) yields the tighter coefficient `(λ s_r / (4 α)) ‖w_x‖² ≤ (λ s_r / α) ‖w_x‖²`, leaving Theorem 1 valid.

3. **Sea-ice boundary observer gain `p₄(t)` (`root.tex:849` vs. `961`, `arXiv:2111.11617v1`)**:
   Equation (100) prints `1 - λ H(t)² / (8 Dᵢ)` inside `p₄(t)`, whereas the backstepping matching condition for `p₄` (`root.tex:961`, `p₄ = c - β (ε q(H, H) - ψ_x(H, H)) = c - β ε q(H, H) + Dᵢ q_x(H, H)`) is uniquely solved by `1 - λ H(t)² / (4 Dᵢ)` (`seaIceGainP4Exact`), differing by `-(λ² H(t)²) / (16 Dᵢ)`.
   - *Resolution*: Discrepancy proved in `Papers.arxiv_2111_11617.seaIceGainP4_lt_exact`, `Papers.arxiv_2111_11617.seaIceGainP4_fails_p4cond`, and `Papers.arxiv_2111_11617.seaIceGainP4_sub_exact`. Because `H(t) ≤ H̄`, the residual `O(H̄²)` is absorbed by choosing `c > c^*` sufficiently large, so Theorem 2 holds both for literal printed `seaIceGainP4` (`theorem2_seaIce_observer_exp_stable`) and exact `seaIceGainP4Exact` (`theorem2_seaIce_observer_exp_stable_exact`).

4. **Sign of `r(x, H) p₃` in sea-ice target perturbation `f(x, H)` (`root.tex:987` vs. `965`, `arXiv:2111.11617v1`)**:
   `root.tex:987` prints `f(x, H) = r(x, H) p₃(H) + φ_H(x, H)`, which fails the target PDE condition for `f` (`root.tex:965`: `r p₃ + φ_H` vs. exact `-r p₃ + φ_H`).
   - *Resolution*: Failure of literal `seaIcePerturbationFLit` proved in `Papers.arxiv_2111_11617.seaIcePerturbationFLit_fails_fcond`; exact cancellation uses `seaIcePerturbationF` (`-r p₃ + φ_H`).

5. **Missing diffusivity factor `Dᵢ` in sea-ice Lyapunov functional `V` (`root.tex:999` vs. `1003`, `arXiv:2111.11617v1`)**:
   Section 4 (`root.tex:999`) writes `V = (1/2) ‖w‖² + (ε / (2 β)) H̃²`, omitting `Dᵢ` in the `H̃²` weight (`seaIceLyapunovLit`), which prevents boundary cancellation of `Dᵢ w(H) w_x(H) = Dᵢ ε H̃ w_x(H)` in `V̇` (`root.tex:1003`) whenever `Dᵢ ≠ 1`.
   - *Resolution*: Disproved on an explicit closed-form eigenmode in `Papers.arxiv_2111_11617.seaIceLyapunovLit_fails_V1dot`. The corrected functional `seaIceLyapunov` with weight `Dᵢ ε / (2 β)` achieves exact cancellation (`hasDerivAt_seaIceLyapunov`) and yields Theorem 2.

6. **Modified Bessel derivative formula (`root.tex:1494`, `arXiv:2111.11617v1`)**:
   Line 1494 prints `d I₁(z) / dz = I₂(z) / z`, which fails at `z = 1` (`d I₁(z)/dz = I₂(z) + I₁(z)/z`). The correct identity used to match the battery observer gain is `d/dz (I₁(z) / z) = I₂(z) / z`.
   - *Resolution*: Disproved by `Papers.arxiv_2111_11617.not_hasDerivAt_besselI_one_eq_besselI_two_div`; the true identity is proved in `PDE.Backstepping.hasDerivAt_besselI_div_pow`.

7. **Positive-electrode battery observer gains `P` and `Q` (`root.tex:1352–1357` vs. `1478–1479` & `1487`, `arXiv:2111.11617v1`)**:
   - The printed gain `P(r, t)` (`root.tex:1352–1354`) prints `I₂(z) / z` instead of `I₂(z) / z²` (equivalently `z² = (λ / D)((Rₚ - r̂ₚ)² - (r - r̂ₚ)²)`).
   - The printed gain `Q(t)` (`root.tex:1355–1357`) prints `(D / Rₚ)((λ / D) / 2 · (Rₚ - r̂ₚ) + 1)` instead of `D((λ / D) / 2 · (Rₚ - r̂ₚ) + 1 / Rₚ)`.
   Both printed formulas fail the backstepping gain matching equations for `P` and `Q` (`root.tex:1478–1479`, `1487`) and the target boundary condition `w̃_x(0, t) = 0`.
   - *Resolution*: Discrepancies proved in `Papers.arxiv_2111_11617.batteryGainPLit_fails_Pcond`, `Papers.arxiv_2111_11617.batteryGainPLit_fails_Pcond_witness`, and `Papers.arxiv_2111_11617.batteryGainQLit_fails_Qcond`. Repaired gains `batteryGainP` and `batteryGainQ` solve the backstepping matching equations and satisfy Theorem 3 (`theorem3_battery_observer_exp_stable`, `theorem3_battery_observer_exp_stable_of_plant`).

8. **Coupled negative-electrode convergence requires initial total-lithium matching (`root.tex:1570`, `arXiv:2111.11617v1`)**:
   Section 5.3.3 (`root.tex:1570`) deduces convergence of the negative-electrode concentration error to zero from `d\hat{n}_{Li}/dt = 0` and positive-electrode stability (Theorem 3) without stating the initial matching condition `n_{Li}(0) = \hat{n}_{Li}(0)`. When `n_{Li}(0) ≠ \hat{n}_{Li}(0)`, mass conservation in both plant and observer forces the negative-electrode volumetric average error `c̄_{s,-}(t) - \hat{c̄}_{s,-}(t)` to converge to `(n_{Li}(0) - \hat{n}_{Li}(0)) / (ε_{s,-} L_-) ≠ 0`, preventing pointwise or volumetric-average convergence to `0`.
   - *Resolution*: Persistence of the nonzero asymptotic discrepancy proved in `Papers.arxiv_2111_11617.neg_volAvg_discrepancy_persists_of_mass_conservation` and for the full coupled PDE-ODE observer in `Papers.arxiv_2111_11617.neg_volAvg_discrepancy_persists_of_coupled_observer`, with a joint Table 3 LFP non-vacuity witness `Papers.arxiv_2111_11617.exists_nontrivial_neg_volAvg_discrepancy_witness`. Under the explicit initial condition `n_{Li}(0) = \hat{n}_{Li}(0)`, `Papers.arxiv_2111_11617.volAvg_neg_exp_converge_of_equal_init` proves exponential decay of `|c̄_{s,-}(t) - \hat{c̄}_{s,-}(t)|` at half the Theorem 3 energy rate.

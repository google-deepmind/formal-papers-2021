# Magnetic Confinement for the 2D Axisymmetric Relativistic Vlasov–Maxwell System in an Annulus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of global classical well-posedness and all-time magnetic confinement for the two-dimensional axisymmetric relativistic Vlasov–Maxwell initial-boundary value problem in an annulus $\Omega = \{x \in \mathbb{R}^2 : r_1 < |x| < r_2\}$, adapted from `arXiv:2111.04583`.

## Formalization Notes

The following discrepancies were identified and verified against the compiled source `mainNoColors.tex` (`arXiv:2111.04583`, DOI `10.3934/krm.2021039`). Each entry documents the exact source statement, gives a compiling Lean 4 counterexample on classical solutions satisfying the paper's standing assumptions, and points to the amended theorem proved under standard Lean axioms.

### 1. Missing $1/r_1$ and $|\lambda|$ in Proposition 2.1

- **Source location**: Proposition 2.1, `mainNoColors.tex:695–713`.
- **Note**: The source states
  $$\|E_r\|_{L^\infty([0,T]\times[r_1,r_2])} \le \|f^0\|_{L^1([r_1,r_2]\times\mathbb{R}^2)} + \lambda,$$
  dropping both the factor $1/r_1$ when passing from $R E_r(t, R) = \int_{r_1}^R r \rho\,dr + r_1 \lambda$ to $E_r(t, R)$ (which exceeds $1$ whenever $0 < r_1 < 1$) and the absolute value $|\lambda|$ for $\lambda \in \mathbb{R}$ (since $\lambda < 0$ is permitted by (1.8) at `mainNoColors.tex:468`). Note also that $\int_{r_1}^{r_2}\int_{\mathbb{R}^2} r |f^0(r, p)|\,dp\,dr$ carries the cylindrical Jacobian $r$.
- **Lean counterexample**: [`exists_counterexample_prop2_1_neg_lambda`](Papers/arxiv_2111_04583/RadialElectricEstimate.lean#L1069) exhibits a global classical vacuum solution on $[r_1, r_2] = [1, 2]$ with $f^0 \equiv 0$ and $\lambda = -1$ (satisfying `IsGlobalVlasovMaxwellSolution`, `HasInitialSupport`, and `HasCornerCompatibility`) for which $|E_r(0, 1)| = 1 > 0 + (-1) = -1$.
- **Formalized statement**: [`abs_radialElectricField_le`](Papers/arxiv_2111_04583/RadialElectricEstimate.lean#L1022) proves
  $$|E_r(t, R)| \le \frac{1}{r_1} \int_{r_1}^{r_2}\int_{\mathbb{R}^2} r |f^0(r, p)|\,dp\,dr + |\lambda| \qquad \forall (t, R) \in [0, T] \times [r_1, r_2].$$

### 2. Fixed Boundary Radius Inside Moving-Characteristic Integrals in Lemma 2.5

- **Source location**: Lemma 2.5, `mainNoColors.tex:854–918`.
- **Note**: Along the characteristic ODEs $(\partial_t \pm \partial_r) P_\pm = B - r j_\theta$ in (2.4), the factor multiplying $j_\theta$ is the spatial coordinate $r$ along the moving characteristic $\tau \mapsto r'(\tau)$. In Lemma 2.5, the reflected formulas for $P_+(t, r_1)$ and $P_+(t, r_2)$ write $(B - r_1 j_\theta)(\tau, r'(\tau))$ or $(B - r_2 j_\theta)(\tau, r'(\tau))$ with a fixed boundary radius $r_1$ or $r_2$ instead of $(B - (\cdot) j_\theta)(\tau, r'(\tau))$.
- **Lean counterexample**: [`charPlus_r2_sub_fixed_radius_formula`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L409) establishes the exact discrepancy $\int_0^t (t - \tau) j_\theta(\tau, r_2 - t + \tau)\,d\tau$ for $0 \le t < r_2 - r_1$, and [`exists_counterexample_lemma2_5_fixed_radius`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L453) constructs a smooth compactly supported Maxwell solution on $[0, 1/2] \times [1, 2]$ with nonnegative $f$ vanishing on $\{r = 1, 2\}$ and $E_\theta^b = 0$ for which the fixed-radius formula at $(t, r) = (1/2, 2)$ is strictly smaller than the true value $P_+(1/2, 2)$.
- **Amended theorems**: [`charPlus_r1_even`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L193), [`charPlus_r1_odd`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L294), [`charPlus_r2_of_ge`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L112), and [`charPlus_r2_of_lt`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean#L126) evaluate $(B - r' j_\theta)(\tau, r'(\tau))$ at the true characteristic radius $r'(\tau)$.

### 3. Cosecant Inversion, External Potential Truncation, and Combined Field Amplitude $\bar{C}(t)$

- **Source locations**: Remark 1.9 (`mainNoColors.tex:608–616`), Hypothesis 1.6 (`mainNoColors.tex:529–583`), Lemma 3.1 (`mainNoColors.tex:1064–1167`), Lemma 4.2 (`mainNoColors.tex:1212–1224`), and Corollary 4.3 (`mainNoColors.tex:1229–1238`).
- **Discrepancies**:
  1. In Remark 1.9 and Lemma 3.1, inverting $\csc(\frac{\pi}{r_2 - r_1}(r - r_1)) \le C_s$ for $C_s, C_t \ge 1$ evaluates $\arcsin(C_s^{-1})$ and $\arcsin(C_t^{-1})$ rather than $\arcsin(C_s)$ and $\arcsin(C_t)$ (as $C_s > 1$ lies outside the domain $[-1, 1]$ of $\arcsin$). In Lemma 3.1, the radial position vector at polar angle $\theta$ is $R(s)\hat{r}(\theta) = R(s)(\cos\theta, \sin\theta)$ rather than $R(s)\hat{r} + \theta\hat{\theta}$. In Hypothesis 1.6, truncating $\psi_{\mathrm{base}}$ symmetrically on $|\psi_{\mathrm{base}}(r)|$ rather than one-sidedly ensures $|\psi_{\mathrm{ext}}(t, r)| \le L_{\mathrm{bar}}(t) + 1$ even if $\psi_{\mathrm{base}}$ takes negative values, while smoothing yields $\psi_{\mathrm{ext}} \in C^2$ so $B_{\mathrm{ext}}$ is $C^1$.
  2. In Lemma 3.1, Lemma 4.2, and Corollary 4.3, the source replaces the bound on $\vec{E} = (E_r, E_\theta)$ by $\tilde{C}(t) e^{C(t)t}$ from Proposition 2.7, omitting the radial electric bound $E_{r,\max} = \frac{1}{r_1}\|f^0\|_{L^1} + |\lambda|$ from Proposition 2.1. When $(f^0, E_\theta^0, B^0, E_\theta^b) = (0, 0, 0, 0)$ and $|\lambda| > 0$ is small, $\tilde{C}(t) = O(\lambda^2)$ while $E_{r,\max} = |\lambda|$, so $|E_r(t, r)| > \tilde{C}(t) e^{C(t)t}$ and the momentum radius exceeds $M_0 + 4\tilde{C}(t)e^{C(t)t}/C(t)$.
- **Lean counterexample**: [`exists_counterexample_lemma4_2_unadjusted_amp`](Papers/arxiv_2111_04583/MomentBoundsAndErrata.lean#L898) constructs a classical IBVP vacuum solution on $[0, 1] \times [1, 2]$ with $(f^0, E_\theta^0, B^0, E_\theta^b) = (0, 0, 0, 0)$ and $\lambda = 10^{-3}$ where a characteristic originating in $[r_1 + \delta_0, r_2 - \delta_0] \times \overline{B}(0, M_0)$ attains momentum norm strictly greater than $M_0 + 4\tilde{C}(s)e^{C(s)s}/C(s)$ at $s = 1/8$.
- **Amended theorems**: [`cscExplicitBar_eq`](Papers/arxiv_2111_04583/ExternalPotential.lean#L247), [`exists_smooth_externalPotential`](Papers/arxiv_2111_04583/ExternalPotential.lean#L453), [`magnetic_confinement_csc`](Papers/arxiv_2111_04583/MagneticConfinement.lean#L927), [`norm_electric_and_mag_le_totalFieldAmp`](Papers/arxiv_2111_04583/ReflectedFieldBounds.lean#L1134), [`momentumSupportRadius_le`](Papers/arxiv_2111_04583/MomentBoundsAndErrata.lean#L731), and [`chargeDensity_and_current_le`](Papers/arxiv_2111_04583/MomentBoundsAndErrata.lean#L770) using the combined field amplitude $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ (`totalFieldAmp`).

### 4. Omitted Corner Compatibility Conditions in Theorem 1.12

- **Source location**: Theorem 1.12, `mainNoColors.tex:648–651`.
- **Note**: Theorem 1.12 asserts existence of a classical $C^1$ global solution assuming only $f^0 \in C^1$, $E_\theta^0, B^0 \in C^1$, and boundary data $E_\theta^b$ without compatibility between initial and boundary data at the space-time corners $(0, r_1)$ and $(0, r_2)$ (note also that $E_\theta^b(\cdot, r_i) \in C^1([0, \infty))$ is required from Section 1.3 / `mainNoColors.tex:493`). Because $j_\theta(0, r_i) = 0$ from compact interior support of $f^0$, any $C^1$ solution satisfying Ampère's law $\partial_t E_\theta = -\partial_r B - j_\theta$ and boundary conditions $E_\theta(t, r_i) = E_\theta^b(t, r_i)$ must satisfy both zeroth- and first-order corner compatibility (`HasCornerCompatibility`):
  $$E_\theta^0(r_i) = E_\theta^b(0, r_i), \qquad \partial_t E_\theta^b(0, r_i) = -(B^0)'(r_i) \qquad (i = 1, 2).$$
- **Lean counterexamples**: [`hasCornerCompatibility_of_global_solution`](Papers/arxiv_2111_04583/CornerCompatibility.lean#L457) proves the necessity of `HasCornerCompatibility`, and [`not_exists_global_solution_without_corner_compat`](Papers/arxiv_2111_04583/CornerCompatibility.lean#L472) gives two explicit smooth compactly supported vacuum counterexamples on $[1, 2]$ ($f^0 \equiv 0$, $\lambda = 0$) where no global $C^1$ solution exists: (1) zeroth-order mismatch $E_\theta^0 \equiv 1$, $B^0 \equiv 0$, $E_\theta^b \equiv 0$, and (2) first-order mismatch $E_\theta^0 \equiv 0$, $B^0(r) = r$, $E_\theta^b \equiv 0$ (which satisfies zeroth-order compatibility).
- **Formalized statement**: [`global_well_posedness`](Papers/arxiv_2111_04583/GlobalWellPosedness.lean#L62) incorporates `HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb` alongside $C^1$ regularity of $E_\theta^b(\cdot, r_i)$ on $[0, \infty)$.

## Source & Attribution

- **Title**: *Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an annulus*
- **Author(s)**: Jin Woo Jang, Robert M. Strain, Tak Kwong Wong
- **Copyright**: Copyright © 2022 Jin Woo Jang, Robert M. Strain, Tak Kwong Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04583 (`arXiv:2111.04583v1`, v1, submitted 2021-11-08); DOI: https://doi.org/10.3934/krm.2021039; *Kinetic and Related Models*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Formalizes all compiled mathematical definitions, assumptions, lemmas, propositions, corollaries, and the two main theorems of `mainNoColors.tex` (`arXiv:2111.04583`), including the full nonlinear $C^1$ local existence iteration (`LocalExistence.lean`), time gluing and continuation (`TimeGluing.lean`, `GlobalContinuation.lean`), uniqueness (`GlobalUniqueness.lean`), and non-vacuous smooth plasma instantiation (`exists_nonvacuous_global_vlasov_maxwell_solution`). The IBVP predicate `IsVlasovMaxwellIBVPOn` also includes the standard incoming zero-flux boundary condition ($f(t, r_1, p) = 0$ for $p_r \ge 0$ and $f(t, r_2, p) = 0$ for $p_r \le 0$), which is automatically satisfied by confined solutions.
- **Amended statements and generalizations**:
  - Four statement discrepancies verified against `mainNoColors.tex` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.
  - **Lemma 5.2 (`vlasov_c1_bound`)** is generalized from $f \in C^2$ to classical $C^1$ IBVP solutions with $C^1$ initial and boundary data via smooth non-autonomous characteristic flow propagation (`SmoothCharacteristicFlow.lean`, `LinearVlasovTransport.lean`, `VlasovDerivativeEstimates.lean`).
  - **Theorem 1.12 (`global_well_posedness`)** holds for all $M_0 \ge 0$ (generalizing $M_0 > 0$).
  - **Theorem 1.13 (`global_magnetic_confinement`, `global_magnetic_confinement_of_nontrivial`)** proves `spatialSupport ⊆ confinementRegion` and `∀ x ∈ spatialSupport, δ < infDist x (∂Ω)` for arbitrary initial data $f^0$ (including $f^0 \equiv 0$) and all $t \ge 0$, and proves `(spatialSupport).Nonempty ∧ δ < setDist (spatialSupport) (∂Ω)` whenever $f^0 \not\equiv 0$ (guarding Mathlib's `sInf ∅ = 0` convention for the trivial $f^0 \equiv 0$ case).
- **Canonical upstream carriers**: Spatial and momentum domains use `EuclideanSpace ℝ (Fin 2)` (`Vec2`); relativistic kinematics use `MeasureTheory.lorentzFactor` and `MeasureTheory.relativisticVelocity`; characteristic flows use `ODE.nonautFlow` (`PaperLib.Analysis.ODE.NonautonomousFlow`); smooth truncations use `MeasureTheory.smoothCutoffRamp` (`PaperLib.Analysis.ODE.LebesgueGronwall`) and `Real.smoothTransition`; moving-boundary Leibniz differentiation uses `intervalIntegral.hasDerivWithinAt_integral_of_continuousOn` (`PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`); and ODE Grönwall bounds use `TauCeti.norm_le_gronwallBound_of_norm_deriv_le` and `TauCeti.norm_sub_le_gronwallBound_of_linearODE`.

## Section-to-Module Map

| Source Section / Statement | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| §1.2–1.4 Equations, cylindrical polar identities, initial/boundary data, potential predicates | [`Defs.lean`](Papers/arxiv_2111_04583/Defs.lean) | `IsVlasovSolutionOn`, `IsMaxwellSolutionOn`, `IsVlasovMaxwellIBVPOn`, `IsGlobalVlasovMaxwellSolution`, `HasInitialSupport`, `HasCornerCompatibility`, `IsBasePotential`, `IsExternalPotential`, `cartesianElectricField_eq_polar`, `norm_polar_combination_sq` |
| §1.4 Hypotheses 1.2 & 1.6, Remarks 1.3–1.11 | [`ExternalPotential.lean`](Papers/arxiv_2111_04583/ExternalPotential.lean) | `isCompact_potentialSublevel`, `movingBar_le`, `exists_bound_of_isExternalPotential`, `cscBasePotential`, `cscExplicitBar_eq`, `exists_smooth_externalPotential` |
| §2.1 Continuity equation, charge conservation, Prop 2.1 | [`RadialElectricEstimate.lean`](Papers/arxiv_2111_04583/RadialElectricEstimate.lean) | `chargeDensity_continuity_eq`, `radial_charge_conservation`, `radialElectricField_eq`, `abs_radialElectricField_le`, `exists_counterexample_prop2_1_neg_lambda` |
| §2.2 Characteristic variables, Lemmas 2.2, 2.3, 2.4 & Figure 1 | [`PoyntingAndCharacteristics.lean`](Papers/arxiv_2111_04583/PoyntingAndCharacteristics.lean) | `charPlus`, `charMinus`, `localEnergy_continuity_eq`, `angularCurrent_cone_bound_le`, `angularCurrent_cone_bound_lt`, `angularCurrent_cone_bound_ge`, `radial_energy_identity` |
| §2.2 Lemma 2.5 & Remark 2.6 | [`ReflectedCharacteristics.lean`](Papers/arxiv_2111_04583/ReflectedCharacteristics.lean) | `charPlus_r1_even`, `charPlus_r1_odd`, `charPlus_r2_of_ge`, `charPlus_r2_of_lt`, `boundaryMagField_r1_eq`, `charPlus_r2_sub_fixed_radius_formula`, `exists_counterexample_lemma2_5_fixed_radius` |
| §2.2 Reflected characteristic wave bounds | [`ReflectedWaveEstimates.lean`](Papers/arxiv_2111_04583/ReflectedWaveEstimates.lean) | `abs_B_le_charPlus_sum`, `abs_Eθ_le_charPlus_diff`, `abs_charPlus_apexLeft_even`, `abs_charPlus_apexLeft_odd`, `abs_charPlus_apexRight_even`, `abs_charPlus_apexRight_odd` |
| §2.2 Energy-flux cone estimates | [`ReflectedEnergyBounds.lean`](Papers/arxiv_2111_04583/ReflectedEnergyBounds.lean) | `initial_energy_integral_le`, `energy_slice_le_init_add_flux`, `remainder_triangle_bounds`, `abs_char_boundary_le` |
| §2.2 Prop 2.7 | [`ReflectedFieldBounds.lean`](Papers/arxiv_2111_04583/ReflectedFieldBounds.lean) | `supNormIcc_B_le_integral_bound`, `abs_Eθ_and_B_le`, `norm_electric_and_mag_le_totalFieldAmp` |
| §3.1–3.2 Characteristic ODEs, Lemmas 3.1 & 3.3 | [`MagneticConfinement.lean`](Papers/arxiv_2111_04583/MagneticConfinement.lean) | `IsCharacteristicOn`, `hasDerivWithinAt_norm_momentum_sq`, `canonical_angular_momentum_identity`, `magnetic_confinement_prototype`, `magnetic_confinement_csc`, `magnetic_confinement_truncated` |
| §3.3 Clamped flow & Cor 3.4 | [`MomentumSupportBounds.lean`](Papers/arxiv_2111_04583/MomentumSupportBounds.lean) | `clampedCharField`, `continuousOn_and_lipschitz_clampedCharField`, `exists_unique_confined_characteristic` |
| §4 $L^\infty$ propagation, Lemma 4.2, Cor 4.3 | [`MomentBoundsAndErrata.lean`](Papers/arxiv_2111_04583/MomentBoundsAndErrata.lean) | `exists_backward_characteristic_of_vlasov_ne_zero`, `vlasov_abs_le_initial_sup`, `confined_support_of_ibvp`, `momentumSupportRadius_le`, `chargeDensity_and_current_le`, `exists_counterexample_lemma4_2_unadjusted_amp` |
| §5.1 Glassey–Schaeffer splitting and light-cone bulk estimates | [`FieldDerivativeEstimates.lean`](Papers/arxiv_2111_04583/FieldDerivativeEstimates.lean) | `deriv_Er_le`, `one_sub_relVelR_pos`, `glassey_bulk_ray_bound` |
| §5.1 Moving-boundary cone differentiation and reflection | [`GlasseySchaefferWaves.lean`](Papers/arxiv_2111_04583/GlasseySchaefferWaves.lean) | `deriv_charPlus_step_bound`, `boundary_reflection_char_eq` |
| §5.1 Lemma 5.1 uniform field derivative bounds | [`DerivativeEstimates.lean`](Papers/arxiv_2111_04583/DerivativeEstimates.lean) | `glassey_schaeffer_deriv_char_bound_uniform`, `glassey_schaeffer_diff_bound`, `deriv_rEθ_and_rB_bound_uniform` |
| §5.2 Smooth characteristic flow, transport, boundary bootstrap & Lemma 5.2 | [`SmoothCharacteristicFlow.lean`](Papers/arxiv_2111_04583/SmoothCharacteristicFlow.lean), [`LinearVlasovTransport.lean`](Papers/arxiv_2111_04583/LinearVlasovTransport.lean), [`VlasovBoundaryBootstrap.lean`](Papers/arxiv_2111_04583/VlasovBoundaryBootstrap.lean), [`VlasovDerivativeEstimates.lean`](Papers/arxiv_2111_04583/VlasovDerivativeEstimates.lean) | `contDiffOn_nonautFlow_joint`, `linearVlasovSol`, `linear_vlasov_solve`, `ibvp_hbdry_and_field_bounds`, `vlasov_c1_bound_uniform`, `vlasov_c1_bound` |
| §6 Corner compatibility necessity, Volterra linear Maxwell solver, vacuum bounds & Picard local existence | [`CornerCompatibility.lean`](Papers/arxiv_2111_04583/CornerCompatibility.lean), [`MaxwellVolterra.lean`](Papers/arxiv_2111_04583/MaxwellVolterra.lean), [`MomentsAndLinearStep.lean`](Papers/arxiv_2111_04583/MomentsAndLinearStep.lean), [`VacuumMaxwellBounds.lean`](Papers/arxiv_2111_04583/VacuumMaxwellBounds.lean), [`LocalExistence.lean`](Papers/arxiv_2111_04583/LocalExistence.lean) | `hasCornerCompatibility_of_global_solution`, `not_exists_global_solution_without_corner_compat`, `exists_linear_maxwell_solution`, `vacuum_maxwell_bounds_from_data`, `exists_local_vlasov_maxwell_ibvp_uniform` |
| §6 Time gluing, uniqueness, continuation & smooth plasma setup | [`TimeGluing.lean`](Papers/arxiv_2111_04583/TimeGluing.lean), [`GlobalUniqueness.lean`](Papers/arxiv_2111_04583/GlobalUniqueness.lean), [`GlobalContinuation.lean`](Papers/arxiv_2111_04583/GlobalContinuation.lean) | `ibvp_glue`, `ibvp_unique_on`, `exists_nonvacuous_plasma_setup`, `exists_global_vlasov_maxwell_solution` |
| §1.5 & §6 Theorems 1.12 & 1.13, Remark 1.14 | [`GlobalWellPosedness.lean`](Papers/arxiv_2111_04583/GlobalWellPosedness.lean) | `global_well_posedness`, `global_magnetic_confinement`, `global_magnetic_confinement_of_nontrivial`, `exists_nonvacuous_global_vlasov_maxwell_solution` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2111_04583'
lake exe axioms --module 'Papers.arxiv_2111_04583'
```

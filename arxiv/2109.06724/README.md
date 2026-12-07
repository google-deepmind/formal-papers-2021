# Immersion and Invariance Orbital Stabilization of Underactuated Mechanical Systems (`arXiv:2109.06724v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jose Guadalupe Romero and Bowen Yi, *"Immersion and invariance orbital stabilization of underactuated mechanical systems with collocated pre-feedback"*, `arXiv:2109.06724v2` (`arxiv_v6.tex`).

## Source & Attribution

- **Title**: *Immersion and invariance orbital stabilization of underactuated mechanical systems with collocated pre-feedback*
- **Author(s)**: Jose Guadalupe Romero, Bowen Yi
- **Copyright**: Copyright © 2021 Jose Guadalupe Romero, Bowen Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06724 (`arXiv:2109.06724v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, analytical lemmas, propositions (Proposition 1 in Section 3 and Proposition 2 in the Appendix, including limiting energy convergence and periodic-orbit attractivity `infDist(x(t), range (π ∘ X)) → 0`), Remarks 1–3, the multi-DOF extension (**D2**), Example 1, and Section 5 benchmark systems (Furuta pendulum and Pendubot) are formalized in Lean 4 inside `namespace Papers.arxiv_2109_06724`. Wilson's level-set theorem (cited in the paper for **Y1**) is replaced by direct constructive 1-DOF periodic-orbit proofs (`ConservativePeriodicOrbits.lean`).

Figures `figfuruta/fig_1.pdf`, `figfuruta/fig_2.pdf` (Example 1 phase portraits), `fig_furuta.eps`, and `pendubot.eps` (Section 5 schematic diagrams) were inspected alongside the source LaTeX. Numerical simulation plots in `figfuruta/` are solver illustrations rather than theorem statements; exact mathematical claims and verified source discrepancies are proved formally below.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2109_06724/Defs.lean) | Notation, **A1**, **A2**–**A3**, Sec. 5 params | `StateVec`, `Underactuated2DOFSystem`, `IIOrbitalDesign`, `FurutaParams`, `PendubotParams` |
| [`ImmersionInvariance.lean`](Papers/arxiv_2109_06724/ImmersionInvariance.lean) | Appendix, Prop. 2 | `IsFBISolution`, `proposition1_ii_orbital_stabilization` |
| [`UnderactuatedMechanical.lean`](Papers/arxiv_2109_06724/UnderactuatedMechanical.lean) | Sec. 2, `u_{\mathrm{PL}}` | `Underactuated2DOFSystem.collocated_preFeedback_iff`, `non_lagrangian_obstruction`, `non_passive_mechanical_energy_obstruction`, `non_separable_potential_criterion` |
| [`TargetPotentialWell.lean`](Papers/arxiv_2109_06724/TargetPotentialWell.lean) | Sec. 3 (Eqs. (14)–(15), (17)) | `conservativeTargetVF`, `conservative_1dof_energy_const_within`, `potential_well_turning_points` |
| [`ConservativePeriodicOrbits.lean`](Papers/arxiv_2109_06724/ConservativePeriodicOrbits.lean) | Sec. 3 **Y1** periodic orbits | `conservative_1dof_periodic_orbit_at_level`, `conservative_1dof_periodic_orbit_through` |
| [`EnergyDecayComparison.lean`](Papers/arxiv_2109_06724/EnergyDecayComparison.lean) | Sec. 3 Eqs. (28), (34) | `damped_oscillator_exp_decay`, `energy_le_comparisonSol` |
| [`ImmersionDesign.lean`](Papers/arxiv_2109_06724/ImmersionDesign.lean) | Sec. 3 **Y1**–**Y3**, FBI, Eq. (32) | `IIOrbitalDesign.hasFDerivAt_targetHamiltonian`, `IIOrbitalDesign.target_hamiltonian_fderiv_representation`, `IIOrbitalDesign.target_fbi_equation`, `IIOrbitalDesign.closedLoop_energy_deriv_eq` |
| [`MainOrbitalStabilization.lean`](Papers/arxiv_2109_06724/MainOrbitalStabilization.lean) | Sec. 3 Prop. 1 | `IIOrbitalDesign.proposition2_ii_orbital_stabilization`, `IIOrbitalDesign.proposition2_of_periodic_domain`, `IIOrbitalDesign.proposition2_well_trapped` |
| [`OrbitalAttractivity.lean`](Papers/arxiv_2109_06724/OrbitalAttractivity.lean) | Problem Formulation & Sec. 3 Prop. 1 orbital attractivity | `IIOrbitalDesign.closedLoop_energy_tendsto_of_bounds`, `IIOrbitalDesign.omegaLimit_attracts_periodic_orbit_of_well`, `IIOrbitalDesign.proposition2_well_trapped_orbital_attractivity` |
| [`DampedPortHamiltonian.lean`](Papers/arxiv_2109_06724/DampedPortHamiltonian.lean) | Sec. 3 Eq. (19) | `IIOrbitalDesign.dampedPortHamiltonianField_lyapunov_deriv`, `IIOrbitalDesign.dampedPortHamiltonianField_asymptotic_stability_in_well` |
| [`MultiplePotentialWells.lean`](Papers/arxiv_2109_06724/MultiplePotentialWells.lean) | Sec. 3 Remark 2 | `LocalPotentialWell`, `LocalPotentialWell.existsUnique_well_trapped_trajectory`, `multiple_minima_disjoint_periodic_orbits`, `multiWellPendubot_distinct_mod_two_pi_wells` |
| [`MultiDOFMechanical.lean`](Papers/arxiv_2109_06724/MultiDOFMechanical.lean) | Sec. 2 Footnote 2 & Sec. 4 **D2** | `UnderactuatedNDOFSystem`, `ndofCanonicalShapingDeriv_matching`, `ndof_lift_periodic_orbit`, `ndof_closedLoop_energy_bound_Icc`, `ndof_closedLoop_orbital_stabilization` |
| [`RotaryDoublePendulum.lean`](Papers/arxiv_2109_06724/RotaryDoublePendulum.lean) | Sec. 2 & Sec. 4 **D2** 3-DOF system | `Underactuated2DOFSystem.toNDOF`, `furutaReactionWheel3DOF`, `furutaReactionWheel3DOF_orbital_stabilization`, `furutaReactionWheel3DOF_offManifold_global_trajectory_exists`, `serialRotaryDoublePendulum_violates_A1` |
| [`CircleOrbitalStabilization.lean`](Papers/arxiv_2109_06724/CircleOrbitalStabilization.lean) | Sec. 3 Remarks 1 & 3, `𝕊 × ℝ` domain | `exists_shapingK_of_m_au_ne_zero`, `IIOrbitalDesign.continuum_nonisolated_periodic_orbits_on_manifold`, `IIOrbitalDesign.proposition2_circle_orbital_stabilization`, `IIOrbitalDesign.no_convergence_to_particular_orbit`, `remark2_not_coordinate_invariant` |
| [`ExamplePortHamiltonian.lean`](Papers/arxiv_2109_06724/ExamplePortHamiltonian.lean) | Sec. 4 Example 1 (Eq. (35)) | `example1_periodic_orbits`, `exists_example1_perturbed_at_neg1_1_global_bounded`, `example1_perturbed_no_unbounded_solution`, `exists_bounded_potential_perturbed_global_escape` |
| [`FurutaPendulum.lean`](Papers/arxiv_2109_06724/FurutaPendulum.lean) | Sec. 5.1 Furuta pendulum | `FurutaParams.toIIOrbitalDesignOn`, `FurutaParams.toIIOrbitalDesign`, `FurutaParams.periodic_orbit_from_initial_angle_in_furutaDom`, `furutaPhysical_printed_s_mismatch`, `furutaPhysical_printed_rho_mismatch`, `furutaPhysical_printed_m_mismatch`, `furutaPhysical_printed_U_mismatch`, `furutaPhysicalParams_well_trapped_nonvacuous` |
| [`PendubotSystem.lean`](Papers/arxiv_2109_06724/PendubotSystem.lean) | Sec. 5.2 Pendubot | `PendubotParams.toIIOrbitalDesign`, `pendubot_section2_preFeedback_witnesses`, `pendubotTargetU_min_at_odd_pi`, `pendubotTargetU_strict_local_min_at_even_pi`, `pendubotPhysical_well_trapped_nonvacuous` |

## Formalization Notes

The following mathematical discrepancies in the compiled source `arXiv:2109.06724v2` (`arxiv_v6.tex`) were verified by explicit counterexamples under standard Lean axioms, together with sharp repairs and downstream proofs:

1. **Section 2 (Eq. (3) and `u_{\mathrm{PL}}`, `arxiv_v6.tex:411-420`; Assumption A2, `arxiv_v6.tex:492`)**:
   - Under Assumption **A1** (`M(q_u)` symmetric with off-diagonal entry `m_{au}(q_u)`), row 1 of Eq. (3) omits the inertial coupling `+ m_{au}(q_u)\ddot{q}_a`, and row 2 / `u_{\mathrm{PL}}` omits the actuated centrifugal term `c_{\mathrm{act}, uu}(q_u)\dot{q}_u^2` (which is nonzero in both Section 5 benchmark models: `-𝒥 a₁ sin(q_u) q̇_u²` in Furuta at `arxiv_v6.tex:976` and `-c₃ sin(q_u) q̇_u²` in Pendubot at `arxiv_v6.tex:1138`). Without these terms, substituting `\ddot{q}_a = u` does not yield Eq. (4). In addition, **A2** states `\bar{c}_u(x_1) \neq 0`, which vanishes at equilibrium configurations in both benchmarks and is never divided by in Proposition 1.
   - **Counterexamples & repair**: `Papers.arxiv_2109_06724.Underactuated2DOFSystem.omitted_mau_term_counterexample`, `Papers.arxiv_2109_06724.Underactuated2DOFSystem.omitted_c_act_uu_mismatch`, `Papers.arxiv_2109_06724.FurutaParams.omitted_mau_counterexample_at_zero`, `Papers.arxiv_2109_06724.FurutaParams.omitted_c_act_uu_mismatch_at_pi_div_four`, and `Papers.arxiv_2109_06724.pendubot_section2_preFeedback_witnesses`. `Satisfies2DOFEulerLagrange` and `collocatedPreFeedback` retain both terms (`Underactuated2DOFSystem.collocated_preFeedback_iff`), and `IIOrbitalDesign` omits the unused `\bar{c}_u \neq 0` condition.

2. **Section 4, Discussion D2 (`arxiv_v6.tex:895-900`)**:
   - Discussion **D2** suggests the serial *rotary double pendulum* with the second pendulum underactuated as an example of an `n`-DOF system whose inertia matrix `M(q_u)` depends solely on the single unactuated coordinate `q_u`. In a serial 3-link rotary double pendulum, however, the actuated base-arm inertia entry `J₀ + c₁ sin²(q_{a2}) + c₂ sin²(q_{a2} + q_u)` depends non-trivially on the actuated intermediate pendulum angle `q_{a2}`, violating **A1** (`Papers.arxiv_2109_06724.serialRotaryDoublePendulum_violates_A1`).
   - **Physical 3-DOF A1 witness**: `Papers.arxiv_2109_06724.furutaReactionWheel3DOF` instantiates **D2** on a genuine Christoffel-consistent 3-DOF Furuta pendulum augmented with a coaxial actuated reaction wheel (`furutaReactionWheel3DOF_eulerLagrange_consistent`, `furutaReactionWheel3DOF_orbital_stabilization`, `furutaReactionWheel3DOF_offManifold_global_trajectory_exists`).

3. **Section 4, Example 1 (Eq. (35), `arxiv_v6.tex:919-941` and `figfuruta/fig_1.pdf`)**:
   - Example 1 considers `\dot{\xi} = J \nabla \mathcal{H}(\xi) + \epsilon_t` with `\mathcal{H}(\xi) = \frac{1}{2}\ln(\xi_1^2 + 1) + \frac{1}{2}\xi_2^2` and `\epsilon_t = [\exp(-t/5), -2\exp(-t/5)]^\top`, claiming an unbounded solution from `(-1, 1)^\top`. Because `W(t) = \sqrt{\mathcal{H}(\xi(t)) + 1}` satisfies `W'(t) \le (\frac{1}{4} + \sqrt{2}) e^{-t/5}` and `\mathcal{H}` is radially unbounded, every forward solution on `[0, \infty)` is uniformly bounded.
   - **Refutation & bounded-potential contrast**: `Papers.arxiv_2109_06724.example1_perturbed_uniform_bounded`, `Papers.arxiv_2109_06724.exists_example1_perturbed_at_neg1_1_global_bounded`, and `Papers.arxiv_2109_06724.example1_perturbed_no_unbounded_solution` refute the unboundedness claim unconditionally; `Papers.arxiv_2109_06724.exists_bounded_potential_perturbed_global_escape` demonstrates that finite-energy-injection escape instead occurs for a bounded potential well `U_{\mathrm{bdd}}(\xi_1) = -(\xi_1^2 + 1)^{-1}`.

4. **Section 5.1, Furuta Pendulum (Eq. (36), `arxiv_v6.tex:988-1014`)**:
   - With `m_{uu} = \mathcal{J}`, `m_{au}(x_1) = \mathcal{J} a_1 \cos(x_1)`, and `\mathcal{K}'(x_1) = -(1 + k_1)/(a_1 \cos(x_1))`, the printed formulas `\mathfrak{s} = -k_1` (line 990), `\rho(x_1) = -(a_3/\mathcal{J})\sin(x_1)` (line 1001), `m(x_1) = \cos(x_1)^{-\kappa_1}` (line 1008), and `U(x_1) = \frac{a_3}{\mathcal{J}\kappa_2}(\cos(x_1)^{-\kappa_2} - 1)` (line 1007) omit the scaling factor `\mathcal{J}` in `\mathfrak{s}`, the factor `1/k_1` in `\rho`, the factor `2` in the exponent of `m`, and the divisor `k_1` in the exponent of `U` whenever `\mathcal{J} \neq 1` or `k_1 \neq 1`.
   - **Counterexamples & repair**: `Papers.arxiv_2109_06724.furutaPhysical_printed_s_mismatch`, `Papers.arxiv_2109_06724.furutaPhysical_printed_rho_mismatch`, `Papers.arxiv_2109_06724.furutaPhysical_printed_m_mismatch`, and `Papers.arxiv_2109_06724.furutaPhysical_printed_U_mismatch` verify all four mismatches on the physical parameters (`\mathcal{J} = 0.0012`, `k_1 = 5`); `FurutaParams.toIIOrbitalDesignOn`, `FurutaParams.well_trapped_orbital_stabilization`, and `furutaPhysicalParams_well_trapped_nonvacuous` prove exact integral compatibility and orbital stabilization with `\mathfrak{s} = -\mathcal{J} k_1`, `\rho(x_1) = -\frac{a_3}{\mathcal{J} k_1}\sin(x_1)`, `m(x_1) = \cos(x_1)^{-2\kappa_1}`, and `U(x_1) = \frac{a_3}{\mathcal{J}\kappa_2}(\cos(x_1)^{-\kappa_2 / k_1} - 1)`.

5. **Section 5.2, Pendubot (Eqs. (38)–(42), `arxiv_v6.tex:1147-1166`)**:
   - Writing the denominator `k_2[c_2 + c_3\cos(x_1)] - c_2 = -\mathfrak{s}(x_1)` without cancelling the leading minus sign flips the signs of Eqs. (38)–(39) (lines 1152–1153), whereas Eqs. (41)–(42) (lines 1163–1165, at `k_2 = -1`) match the corrected signs up to the positive normalization factor `(2 c_2 + c_3)^2` and additive offset `-U(0)`. Furthermore, Eq. (40) (line 1159) states minima at `q_u = \pm n\pi` with `n > 1`, which omits the upright equilibrium `n = 1` (`q_u = \pi`, used in line 1170) and includes even multiples `2 k \pi` that are non-global strict local minima (`U(\pi) < U(2 k \pi)`) with the actuated link downward.
   - **Counterexamples & repair**: `Papers.arxiv_2109_06724.pendubot_printed_rhopen_sign_mismatch`, `Papers.arxiv_2109_06724.pendubot_printed_betapen_sign_mismatch`, `Papers.arxiv_2109_06724.pendubot_integral_m_and_U_at_zero_ne`, `Papers.arxiv_2109_06724.pendubotTargetU_even_pi_gt_odd_pi`, and `Papers.arxiv_2109_06724.pendubotTargetU_strict_local_min_at_even_pi`; repaired identities and stabilization are proved in `pendubot_rho_k2_eq`, `pendubot_beta_k2_eq`, `pendubot_integral_m_and_U_eq`, `pendubotTargetU_min_at_odd_pi`, `PendubotParams.toIIOrbitalDesign`, and `pendubotPhysical_well_trapped_nonvacuous`.

## Verification

All declarations across the 17 modules in `Papers.arxiv_2109_06724` compile cleanly under Lean `v4.36.0` (`module` system) and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

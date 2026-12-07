# Kinetic Interaction Morawetz and Concentration Estimates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nima Moini, *Kinetic interaction Morawetz and concentration estimates*
(`arXiv:2109.05004v1`), proven unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical Euclidean phase spaces `EuclideanSpace ℝ (Fin n)`.

## Source & Attribution

- **Title**: *Kinetic interaction Morawetz and concentration estimates*
- **Author(s)**: Nima Moini
- **Copyright**: Copyright © 2021 Nima Moini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05004 (`arXiv:2109.05004v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2109_05004` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Mesoscopic evolutions and conservation laws**: Formalizes mesoscopic interaction operators
  (vanishing `0`-th, `1`-st, and `2`-nd velocity moments), classical transport-interaction PDEs and
  characteristic ODEs, global conservation of total mass `M`, energy `E`, and momentum `V`,
  propagation of second-order spatial localization, single-particle virial/uncertainty bounds, and
  the single-particle kinetic Morawetz estimate on bounded spatial regions in arbitrary dimension
  `n : ℕ`.
- **Hard-sphere Boltzmann operator**: Instantiates the hard-sphere collision kernel
  `B(z, ω) = |⟪z, ω⟫|` on `ℝⁿ × 𝕊ⁿ⁻¹`, establishes four-fold weak collisional symmetrization and
  conservation of mass, momentum, and energy on Schwartz velocity slices, and constructs an explicit
  strictly positive 3D travelling Gaussian/Maxwellian kinetic distribution satisfying both the free
  transport PDE and the hard-sphere Boltzmann equation.
- **Kinetic interaction Morawetz estimate**: Proves the uniform bound `|A_L(t)| ≤ (M + E)²` (strict
  `<` when `M > 0`), the blind-cone complement integral estimate, and the kinetic interaction
  Morawetz estimate on `B(x₀, R)` in arbitrary spatial dimension `n : ℕ` (using three canonical
  observers on `∂B(0, R)` with apex half-angle `c = 1 / 20` for `n ≥ 2` and direct regularized
  Morawetz estimates for `n < 2`).
- **Interaction relative angular norm and uncertainty**: Proves exact linear growth of the
  two-particle virial, the uniform a priori upper bound on the interaction relative angular norm
  `‖f‖_{IG}`, and the divergence `lim_{t → ∞} U_I(t) = ∞` for localized solutions with positive
  two-particle relative kinetic energy (including nontrivial continuous initial data in dimension `n ≥ 1`).
- **Time-averaged interaction concentration**: Decomposes two-particle phase space into the
  punctured blind cone bundle `Γ(c, v)`, near-complement `M_R(c, v)`, and far-complement
  `N_R(c, v)` to prove Cesàro convergence of interactions inside `Γ(c, v)` to `M²` for all
  `c, v > 0` in arbitrary spatial dimension `n : ℕ`, and instantiates all main estimates
  simultaneously on the concrete 3D Maxwellian/Boltzmann distribution.

## Module Structure & Source Correspondence

| Module | Source (`arXiv:2109.05004v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_05004/BlindCone.lean` | Section 2 Eq. (2.3), Eq. (2.5); Section 4 Def. 4.1, Def. 4.2, sets `M_R`, `N_R` | `blindCone`, `sin_sq_angle_ge_of_not_mem_blindCone`, `hasDerivAt_inner_unit_add_smul`, `morawetzObserver₁`–`₃`, `blindCone_inter_three_observers_eq_empty`, `puncturedBlindCone`, `puncturedBlindConeBundle`, `nearComplementSet`, `farComplementSet`, `farComplementSet_angular_lower_bound` |
| `Papers/arxiv_2109_05004/Mesoscopic.lean` | Section 1 Def. 1.1, Eqs. (1.1)–(1.7) | `IsMesoscopicInteraction`, `IsClassicalKineticPDE`, `IsCharacteristicODE`, `IsMesoscopicSolution`, `totalMass_eq`, `totalEnergy_eq`, `totalMomentum_eq`, `HasSpatialLocalization`, `singleAngularMomentum_eq`, `singleRelAngularNorm_le`, `tendsto_singleUncertainty_atTop`, `integrableOn_localEnergy_Ioi` |
| `Papers/arxiv_2109_05004/BoltzmannExample.lean` | Section 1 lines 83–106 (hard-sphere Boltzmann operator and collisional invariants) | `hardSphereKernel`, `isBoltzmannCollisionKernel_hardSphereKernel`, `hardSphereCollisionOp`, `hardSphere_weak_symmetrization`, `gaussianKineticProfile`, `gaussianVelocitySlice`, `hardSphereCollisionOp_gaussianKineticProfile_eq_zero` |
| `Papers/arxiv_2109_05004/InteractionMorawetzBulk.lean` | Section 2 regularized radial angular dissipation bulk estimate (Eq. (2.2)) | `integrableOn_twoParticleRadialBulk_Ioi`, `twoParticleRadialBulk_Ioi_le`, `twoParticleRadialBulk_Ioi_lt` |
| `Papers/arxiv_2109_05004/InteractionMorawetz.lean` | Section 2 Def. 2.1, unnumbered Remark / Eq. (2.1), Eq. (2.4), Theorem 2.1 | `twoParticleLocalizedAngularMomentum`, `abs_twoParticleLocalizedAngularMomentum_le`, `twoParticleLocalizedAngularMomentum_lt`, `morawetzComplementIntegral_lt`, `morawetzComplementIntegral_lt_of_pos`, `interactionMorawetzConstant`, `integrableOn_interactionMorawetz`, `interaction_morawetz_estimate` |
| `Papers/arxiv_2109_05004/InteractionUncertainty.lean` | Section 3 Lemma 3.1, Def. 3.1, Def. 3.2, Theorem 3.1 | `twoParticleVirial_eq`, `interactionUncertainty`, `interactionRelAngularNorm`, `interactionRelAngularNorm_le`, `interactionRelAngularNorm_lt`, `tendsto_interactionUncertainty_atTop`, `tendsto_interactionUncertainty_atTop_of_continuous` |
| `Papers/arxiv_2109_05004/Concentration.lean` | Section 4 Eq. (4.1), Theorem 4.1, joint 3D instantiation | `twoParticleBundleMass`, `tendsto_twoParticleTotalMass_cesaro`, `integrableOn_nearComplementMass`, `farComplementMass_le`, `tendsto_puncturedBlindCone_cesaro`, `gaussianKineticProfile_concentration_and_morawetz_witness` |

## Formalization Notes

The formalization matches the mathematical statements and proofs of `arXiv:2109.05004v1` while incorporating the minimal hypotheses and typographical clarifications needed for formal validity on `EuclideanSpace ℝ (Fin n)`:

- **Dimension coverage (`n : ℕ`) and three-observer geometry (Eq. (2.5) and Theorem 2.1)**:
  - The single-particle kinetic Morawetz estimate (Eq. (1.7), `IsMesoscopicSolution.integrableOn_localEnergy_Ioi`), the blind-cone complement Morawetz estimate (Eq. (2.4), `IsMesoscopicSolution.integrableOn_morawetzComplementIntegral`, `IsMesoscopicSolution.morawetzComplementIntegral_lt`, `IsMesoscopicSolution.morawetzComplementIntegral_lt_of_pos`), the kinetic interaction Morawetz estimate (Theorem 2.1, `IsMesoscopicSolution.integrableOn_interactionMorawetz`, `IsMesoscopicSolution.interaction_morawetz_estimate`), and the time-averaged concentration theorem (Theorem 4.1, `IsMesoscopicSolution.integrableOn_nearComplementMass`, `IsMesoscopicSolution.tendsto_puncturedBlindCone_cesaro`) hold for all spatial dimensions `n : ℕ` without restricting `2 ≤ n`.
  - The three-observer blind-cone covering statement (`blindCone_inter_three_observers_eq_empty`, Eq. (2.5)) keeps `2 ≤ n` because in dimension `n = 1` the unit sphere `S⁰` has only two points and three observers on `∂B(0, R)` with disjoint blind cones do not exist. For `n < 2`, Theorem 2.1 is proved directly from the regularized two-particle Morawetz derivative weight (and Eq. (2.4) uses trivial relative velocity for `n = 0`).
  - In the radial bulk estimate and Eq. (2.4), bounding the regularized two-particle radial flux via Cauchy–Schwarz and the two-particle relative kinetic energy identity yields `|∫ regFluxTerm| ≤ (1 / 2) √(8 M³ E)` and hence the sharp manuscript bound `≤ (M + E)²` unconditionally (`IsMesoscopicSolution.twoParticleRadialBulk_Ioi_le`) and strictly `< (M + E)²` when `0 < totalMass f 0` (`IsMesoscopicSolution.twoParticleRadialBulk_Ioi_lt`, `IsMesoscopicSolution.morawetzComplementIntegral_lt_of_pos`; unconditionally `< (M + E)² + 1` in `IsMesoscopicSolution.morawetzComplementIntegral_lt`, since `f ≡ 0` fails strict `< 0`).
  - In Theorem 2.1, accounting for the factor of `2` between the shifted-observer ball radius `2R` and the scaling factor `R⁻¹` yields `(2 / sin²(1 / 20)) (M + E)²` per observer using `morawetzApexAngle = 1 / 20` (total `6 / sin²(1 / 20)` for `n ≥ 2` and `8` for `n < 2`), so the explicit constant `interactionMorawetzConstant (totalMass f 0) (totalEnergy f 0) = (13 / Real.sin morawetzApexAngle ^ 2) * (M + E) ^ 2 + 1` satisfies the existential `W(M, E)` bound of Theorem 2.1 across all `n : ℕ`.
- **Non-degeneracy guard `M > 0` in the unnumbered Section 2 Remark / Eq. (2.1)**:
  - The strict inequality `A_L(t) < (M + E)²` in Eq. (2.1) fails for the zero solution `f ≡ 0`. The formalization proves `|A_L(t)| ≤ (M + E)²` unconditionally (`IsMesoscopicSolution.abs_twoParticleLocalizedAngularMomentum_le`) and establishes strict `A_L(t) < (M + E)²` under the minimal positivity guard `0 < totalMass f 0` (`IsMesoscopicSolution.twoParticleLocalizedAngularMomentum_lt`).
- **Dimension and non-degeneracy guards in Theorem 3.1**:
  - The strict upper bound on `‖f‖_{IG}` and the divergence `lim_{t → ∞} U_I(t) = ∞` require non-degeneracy (`f ≡ 0` and dimension `n = 0` violate both, and `lim_{t → ∞} U_I(t) = ∞` requires positive two-particle relative kinetic energy). The formalization proves the non-strict bound `interactionRelAngularNorm f ≤ twoParticleInitialLocalizationBound f` unconditionally (`IsMesoscopicSolution.interactionRelAngularNorm_le`), proves the strict inequality `<` under `1 ≤ n` and `0 < totalMass f 0` (`IsMesoscopicSolution.interactionRelAngularNorm_lt`), and proves `Tendsto (interactionUncertainty f) atTop atTop` under `0 < twoParticleRelEnergy f 0` (`IsMesoscopicSolution.tendsto_interactionUncertainty_atTop`, along with `IsMesoscopicSolution.tendsto_interactionUncertainty_atTop_of_continuous` for continuous initial data in dimension `1 ≤ n` with `0 < totalMass f 0`).
- **Typographical repairs in Section 4 (Eq. (4.1) and Theorem 4.1)**:
  - The four-fold integration measure written as `dξ dx dξ₀ dξ₀` in Eq. (4.1) and Theorem 4.1 is formalized as the intended phase-space product measure over `((x₀, ξ₀), (x, ξ))` (`dξ dx dξ₀ dx₀`).
  - In the proof of Theorem 4.1, the intermediate `N_R(c, v)` angular lower bound written as `Rv - cos(c)` in the manuscript is formalized as `R * v * (1 - Real.cos c)` (`farComplementSet_angular_lower_bound`, `IsMesoscopicSolution.farComplementMass_le`), matching the manuscript's subsequent `liminf` inequality.
  - In Definition 4.1, the prose notation `K_{x₀, ξ₀}(x, c)` is aligned with the displayed three-parameter definition `K_{x₀, ξ₀}(x, c, v)` (`puncturedBlindCone x₀ ξ₀ x c v`), and Definition 4.2 is formalized as `puncturedBlindConeBundle c v`.
- **Characteristic formulation of Eq. (1.1)–(1.2)**:
  - `IsMesoscopicSolution` formulates the evolution via the characteristic ODE (Eq. (1.2)) with locally time-uniform integrable characteristic bounds on `I` and finite initial moments (Eq. (1.3)), and `IsClassicalKineticPDE.isCharacteristicODE` proves that every classical solution of PDE (1.1) satisfies Eq. (1.2).

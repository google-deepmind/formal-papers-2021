# Formalization of `arXiv:2103.12259`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, stabilization theory, discrete numerical
formulation, and constitutive models from Shashank Menon and Xiaoyu Song, *A stabilized
computational nonlocal poromechanics model for dynamic analysis of saturated porous media*.

## Formalization Notes

All citations below refer to Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal
poromechanics model for dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

### 1. Sign of the Stabilization First Variations (Section 2.2, following Eqs. (21) and (28))

- **Source location**: Section 2.2, prose following Eq. (21) and Eq. (28) in `arXiv:2103.12259v1`.
- **Statement in source**: The text remarks that for positive $\underline{\beta}$ (respectively,
  positive $\underline{\lambda}$), given an increment $\mathrm{d}\underline{\boldsymbol{Y}}$
  (respectively, $\mathrm{d}\underline{\Phi}_w$), the first variation
  $\mathrm{d}\mathscr{W}_s = \int_{\mathcal{H}} \overline{\underline{T}}^s_i \,
  \mathrm{d}\underline{Y}_i \, \mathrm{d}V'$ (Eq. (20)) and
  $\mathrm{d}\mathscr{V}_s = \int_{\mathcal{H}} \underline{\mathcal{Q}}^s \,
  \mathrm{d}\underline{\Phi} \, \mathrm{d}V'$ (Eq. (27)) are always positive.
- **Note**: Because $\mathrm{d}\mathscr{W}_s$ and $\mathrm{d}\mathscr{V}_s$
  are first variations linear in the increment, they vanish identically at every uniform state
  (where $\underline{\boldsymbol{\mathcal{R}}}^s = \boldsymbol{0}$ or
  $\underline{\mathcal{R}}^w = 0$) and reverse sign to strictly negative values upon negating the
  increment at any nonuniform state. Moreover, even the quadratic energies
  $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}})$ and
  $\mathscr{V}_s(\mathrm{d}\underline{\Phi})$ vanish on nonzero linear (uniform) increments.
- **Lean counterexamples**: On the 3D spherical horizon $B(\boldsymbol{0}, 1) \subset \mathbb{R}^3$
  with unit weight $\omega \equiv 1$, positive-definite shape tensor, and strictly positive
  proportional stabilization weights $\underline{\beta}, \underline{\lambda} > 0$,
  - `Papers.arxiv_2103_12259.exists_solidStabFirstVariation_nonpos_fin_three`
    (`Papers/arxiv_2103_12259/NonlocalKinematics.lean`) and
  - `Papers.arxiv_2103_12259.exists_fluidStabFirstVariation_nonpos_fin_three`
    (`Papers/arxiv_2103_12259/NonlocalKinematics.lean`)
  exhibit (1) identically vanishing first variation at a uniform state, (2) strictly negative first
  variation at a smooth nonuniform state under increment reversal, and (3) vanishing quadratic
  stabilization energy on a nonzero linear increment.
- **Amended statements**: The sharp positive-definite quantities are the quadratic stabilization
  energy $\mathscr{W}_s(\mathrm{d}\underline{\boldsymbol{Y}})$ and dissipation
  $\mathscr{V}_s(\mathrm{d}\underline{\Phi})$ (equivalently, the finite energy increment from any
  uniform state or half the second variation), which are strictly positive if and only if the
  nonuniform part is nonzero somewhere in $B(\boldsymbol{0}, \delta)$, and in particular on every
  nonzero continuous zero-energy mode:
  `solidStabEnergy_pos_iff`, `solidStabEnergy_pos_of_zeroEnergyMode`,
  `fluidStabDissipation_pos_iff`, and `fluidStabDissipation_pos_of_zeroEnergyMode`
  (`Papers/arxiv_2103_12259/NonlocalKinematics.lean`).

### 2. Influence Weight and Dual Bond Vector in the Stabilized Momentum Balance (Section 2.2, Eq. (32))

- **Source location**: Section 2.2, Eq. (32) in `arXiv:2103.12259v1`.
- **Statement in source**: Substituting the simplified stabilized effective force state (Eq. (24))
  into the correspondence momentum balance (Eq. (9)), Eq. (32) prints the stabilization terms
  $\frac{GC}{\omega_0} \underline{\boldsymbol{\mathcal{R}}}^s$ and
  $\frac{GC}{\omega_0} \underline{\boldsymbol{\mathcal{R}}}^{'s}$ without the scalar influence
  weight factor $\underline{\omega}$ (contrast Eq. (24) and the fluid mass balance Eq. (33), where
  $\underline{\omega}$ multiplies both the correspondence and stabilization terms), and prints
  $\boldsymbol{\xi}$ rather than the dual bond vector $\boldsymbol{\xi}' = -\boldsymbol{\xi}$ in
  the second bracket.
- **Formalized statement**: `Papers.arxiv_2103_12259.SatisfiesMomentumBalanceStabilized`
  (`Papers/arxiv_2103_12259/NonlocalKinematics.lean`) retains the scalar influence weight
  $\underline{\omega}$ on the stabilization terms and the dual bond vector
  $\boldsymbol{\xi}' = -\boldsymbol{\xi}$ in accordance with Eqs. (9) and (24).
  `Papers.arxiv_2103_12259.satisfiesMomentumBalanceStabilized_iff_of_unit_weight` shows that for
  unit weight $\underline{\omega} \equiv 1$ this coincides with the unweighted stabilization form.

### 3. Pointwise vs. Integrated Fluid Dissipation Micropotential (Section 2.3, Eq. (48))

- **Source location**: Section 2.3, Eq. (48) (between Eqs. (47) and (49)) in `arXiv:2103.12259v1`.
- **Statement in source**: Substituting the 3D linear pressure field
  $p_w(\boldsymbol{x}) = \mathscr{C}_2 (\boldsymbol{1} \cdot \boldsymbol{x})$ (Eq. (47)) into
  $w^f = \frac{1}{2} K_p \Phi^2 / |\boldsymbol{\xi}|$ (Eq. (46)), Eq. (48) writes
  $w^f = \frac{1}{2} K_p \mathscr{C}_2^2 \xi$ with $\xi = |\boldsymbol{\xi}|$.
- **Note**: Pointwise along a bond $\boldsymbol{\xi} = \boldsymbol{x}' -
  \boldsymbol{x}$, $\Phi = \mathscr{C}_2 (\boldsymbol{1} \cdot \boldsymbol{\xi})$, so the exact
  micropotential is the orientation-dependent expression
  $w^f(\boldsymbol{\xi}) = \frac{1}{2} K_p \mathscr{C}_2^2 (\boldsymbol{1} \cdot
  \boldsymbol{\xi})^2 / |\boldsymbol{\xi}|$, which disagrees pointwise with the radial formula
  $\frac{1}{2} K_p \mathscr{C}_2^2 |\boldsymbol{\xi}|$ (for instance, it vanishes along any bond
  orthogonal to $\boldsymbol{1} = (1, 1, 1)$). Crucially, integrating the exact directional
  micropotential over the 3D spherical horizon $B(\boldsymbol{x}, \delta)$ annihilates the
  cross terms $\xi_i \xi_j$ ($i \ne j$) by symmetry and averages $(\boldsymbol{1} \cdot
  \hat{\boldsymbol{\xi}})^2$ to $1$ on $S^2$, recovering the paper's exact integrated dissipation
  $\mathscr{V} = \frac{\pi K_p \delta^4}{4} \mathscr{C}_2^2$ (Eq. (49)) and exact
  micro-conductivity $K_{p,3d} = \frac{6 k_w}{\pi \delta^4}$ (Eq. (52)).
- **Lean counterexample**: `Papers.arxiv_2103_12259.exists_fluidBondDissipation_linearPressure3D_ne_radial`
  (`Papers/arxiv_2103_12259/StabilizationParameters.lean`), witnessed on the orthogonal bond
  $\boldsymbol{\xi} = (\delta/2, -\delta/2, 0) \in B(\boldsymbol{0}, \delta)$.
- **Amended statements**: `peridynamicFluidDissipation_affine`,
  `peridynamicFluidDissipation_linearPressure3D`, and
  `peridynamicFluidDissipation_linearPressure3D_eq_classical_iff`
  (`Papers/arxiv_2103_12259/StabilizationParameters.lean`), which integrate the exact directional
  micropotential over $B(\boldsymbol{x}, \delta)$ without the pointwise radial substitution and
  confirm $K_{p,3d} = \frac{6 k_w}{\pi \delta^4}$.

### 4. Signs of the Nodal Pressure Derivatives of $\vec{\mathcal{T}}_i$ (Section 3.4)

- **Source location**: Section 3.4, nodal pressure derivative equations for $\vec{\mathcal{T}}_i$ in
  `arXiv:2103.12259v1`.
- **Statement in source**: Section 3.4 prints
  $\frac{\partial \vec{\mathcal{T}}_i}{\partial p_i} = \sum_{j=1}^{\mathscr{N}_i}
  \underline{\omega} (\boldsymbol{K}_{(i)})^{-1} \boldsymbol{\xi}_{ij} V_j$ and
  $\frac{\partial \vec{\mathcal{T}}_i}{\partial p_j} = -\underline{\omega}
  (\boldsymbol{K}_{(j)})^{-1} \boldsymbol{\xi}_{ji} V_j$ (further specializing to small strain
  $J \widetilde{\boldsymbol{F}}^{-\mathsf{T}} = \boldsymbol{1}$).
- **Note**: Under the paper's sign convention
  $\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} - p_w \boldsymbol{1}$
  (Section 1; Section 2.1, Eq. (9)), the
  self-bond term carries a minus sign in $p_i$ and the dual neighbor-bond term carries a double
  minus sign (plus sign) in $p_j$. Consequently, the exact derivatives carry the opposite signs
  (and include the finite-deformation Piola factors $J_i \widetilde{\boldsymbol{F}}_{(i)}^{-\mathsf{T}}$
  and $J_j \widetilde{\boldsymbol{F}}_{(j)}^{-\mathsf{T}}$):
  $\frac{\partial \vec{\mathcal{T}}_i}{\partial p_i} = -\sum_{j \in \mathcal{H}_i} \omega_{ij}
  J_i \widetilde{\boldsymbol{F}}_{(i)}^{-\mathsf{T}} \boldsymbol{K}_{(i)}^{-1}
  \boldsymbol{\xi}_{ij} V_j$ and
  $\frac{\partial \vec{\mathcal{T}}_i}{\partial p_l} = +\omega_{li} J_l
  \widetilde{\boldsymbol{F}}_{(l)}^{-\mathsf{T}} \boldsymbol{K}_{(l)}^{-1}
  \boldsymbol{\xi}_{li} V_l$. Even when $\widetilde{\boldsymbol{F}} \equiv \boldsymbol{1}$, both
  printed expressions have the opposite sign to the exact derivatives.
- **Lean counterexample**: `Papers.arxiv_2103_12259.erratum_force_pressure_sign_cubicGrid`
  (`Papers/arxiv_2103_12259/DiscreteCounterexamples.lean`), evaluated on the 3D uniform cubic
  lattice `Fin 3 → Fin 5` with $\widetilde{\boldsymbol{F}} \equiv \boldsymbol{1}$,
  $\omega \equiv \omega_c > 0$, $V \equiv V_0 > 0$, and $\Delta x \ne 0$ at boundary node
  $b = (0, 2, 2)$ and interior pair $c = (2, 2, 2)$, $l = (3, 2, 2)$.
- **Amended statements**: `discreteForceUnstab_hasFDerivAt_p`,
  `discreteForceUnstab_deriv_p_self`, and `discreteForceUnstab_deriv_p_neighbor`
  (`Papers/arxiv_2103_12259/DiscreteLinearization.lean`).

### 5. Two-Hop Stencil Dependence in Fluid Flow Linearization (Sections 3.3–3.4)

- **Source location**: Section 3.3 (incremental fluid flow linearization equations) and Section 3.4
  (correspondence fluid flow derivative equations) in `arXiv:2103.12259v1`.
- **Statement in source**: The incremental expansions write $\delta \mathcal{Q}_i$ and
  $\delta \mathcal{Q}^s_i$ solely as linear combinations of the 1-hop star potential variations
  $\delta \underline{\Phi}_{il} = \delta p_l - \delta p_i$ ($l \in \mathcal{H}_i$), corresponding
  to a 1-hop nodal stencil $\{i\} \cup \mathcal{H}_i$.
- **Note**: Because the dual bond contributions $\underline{\mathcal{Q}}_{ji}$
  and $\underline{\mathcal{R}}^w_{ji}$ depend on the neighbor nonlocal pressure gradient
  $\widetilde{\boldsymbol{\nabla}\Phi}_{(j)}$, which sums over $r \in \mathcal{H}_j$, both
  $\mathcal{Q}_i$ and $\mathcal{Q}^s_i$ depend nontrivially on 2-hop neighbors
  $m \in \mathcal{H}_j \setminus (\{i\} \cup \mathcal{H}_i)$ (analogously, $\vec{\mathcal{T}}_i$
  and $\vec{\mathcal{T}}^s_i$ depend on 2-hop displacements through
  $\widetilde{\boldsymbol{F}}_{(j)}$).
- **Lean counterexample**: `Papers.arxiv_2103_12259.erratum_flow_twoHop_cubicGrid`
  (`Papers/arxiv_2103_12259/DiscreteCounterexamples.lean`), on the 3D uniform cubic lattice
  `Fin 3 → Fin 5` at interior node $c = (2, 2, 2)$, neighbor $j = (3, 2, 2) \in \mathcal{H}_c$,
  and 2-hop node $m = (4, 2, 2) \notin \{c\} \cup \mathcal{H}_c$: two pressure fields agreeing
  identically on $\{c\} \cup \mathcal{H}_c$ produce distinct $\mathcal{Q}_c$ and distinct
  $\mathcal{Q}^s_c$, with exact nonzero 2-hop derivatives
  $\partial \mathcal{Q}_c / \partial p_m = -k_w / (4 \Delta x^2)$ and
  $\partial \mathcal{Q}^s_c / \partial p_m = -G K_p \omega_c V_0 / (2 \omega_0)$.
- **Amended statements**: `discreteFlowUnstab_hasFDerivAt_p`, `discreteFlowStab_hasFDerivAt`,
  `discreteForceUnstab_hasFDerivAt_u`, and `discreteForceStab_hasFDerivAt`
  (`Papers/arxiv_2103_12259/DiscreteLinearization.lean`), which provide the exact Fréchet
  derivatives retaining all 1-hop and 2-hop contributions.

### 6. Volume-Index Typo $V_j$ vs. $V_l$ in $\partial \widetilde{\boldsymbol{\nabla}\Phi}_i / \partial \underline{\Phi}_{il}$ (Section 3.4)

- **Source location**: Section 3.4, nonlocal pressure gradient derivative equation in
  `arXiv:2103.12259v1`.
- **Statement in source**: Section 3.4 writes
  $\frac{\partial \widetilde{\boldsymbol{\nabla}\Phi}_i}{\partial \underline{\Phi}_{il}} =
  \underline{\omega} \boldsymbol{\xi}_{il} (\boldsymbol{K}_{(i)})^{-1} V_j$ with the outer
  summation index $V_j$ instead of the bond index $V_l$ (contrast the analogous solid deformation
  gradient derivative earlier in Section 3.4, which prints $V_l$).
- **Note**: On a uniform grid where all material-point volumes are equal
  ($V_l = V_j$, as assumed in the Section 3.1 uniform-grid implementation), the two expressions
  coincide. For general variable-volume meshfree discretizations ($V_l \ne V_j$), differentiating
  $\widetilde{\boldsymbol{\nabla}\Phi}_{(i)} = (\sum_{r \in \mathcal{H}_i} \omega_{ir}
  \underline{\Phi}_{ir} \boldsymbol{\xi}_{ir} V_r) \boldsymbol{K}_{(i)}^{-1}$ with respect to
  $\underline{\Phi}_{il}$ selects the $r = l$ term and therefore carries the neighbor volume
  $V_l$ rather than $V_j$.
- **Lean counterexample**: `Papers.arxiv_2103_12259.erratum_nonlocalPressGrad_volume_factor`
  (`Papers/arxiv_2103_12259/DiscreteCounterexamples.lean`), on `Fin 3 → Fin 5` with any volume
  assignment satisfying $V_l \ne V_j$ and invertible $\boldsymbol{K}_{(c)}$.
- **Formalized statement**: `discreteNonlocalPressGrad_deriv_neighbor`
  (`Papers/arxiv_2103_12259/DiscreteLinearization.lean`).

## Source & Attribution

- **Title**: *A stabilized computational nonlocal poromechanics model for dynamic analysis of saturated porous media*
- **Author(s)**: Shashank Menon, Xiaoyu Song
- **Copyright**: Copyright © 2021 Shashank Menon, Xiaoyu Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12259 (`arXiv:2103.12259v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms, no open-conjecture hypotheses, and zero
`sorry`s.

- **Formalized in full**:
  - **Section 2.1**: Mixture density, peridynamic bond kinematics, general two-phase momentum and
    mass balance equations, shape tensor symmetry/positive-definiteness/3D closed form, nonlocal
    deformation and fluid pressure gradients, nonlocal Darcy law, and multiphase correspondence
    operators.
  - **Section 2.2**: Nonuniform solid deformation and fluid potential decompositions, zero-energy
    mode annihilation and existence in 3D, quadratic stabilization strain/dissipation energies,
    variational first-variation adjoint identities, proportional stabilization weights simplifying
    the projection terms, coupled stabilized balance equations, and sharp quadratic positivity
    theorems eliminating all nonzero continuous zero-energy modes.
  - **Section 2.3**: Exact 3D Euclidean spherical-ball horizon integrals, microelastic solid energy
    equivalence yielding $C_{3d} = 18 K^e / (\pi \delta^4)$, and directional fluid bond dissipation
    integration yielding $K_{p,3d} = 6 k_w / (\pi \delta^4)$.
  - **Section 3.1–3.4**: Hybrid meshfree spatial discretization, 3D uniform cubic-lattice shape
    tensor and checkerboard zero-energy mode, global discrete momentum and fluid mass conservation,
    Newmark time integration with full Jury unconditional stability characterizations
    ($\beta_1 \ge \beta_2 \ge 1/2$ and $\beta_3 \ge 1/2$), coupled $2 \times 2$ block Newton step,
    exact Fréchet chain-rule global and local tangent operators, Algorithm 1 nested-loop assembly
    equivalence, and exact material-point correspondence linearizations.
  - **Section 4.1–4.4 (mathematical models & loading profiles)**: Isotropic fourth-order elasticity
    tensor (bridged to `Elasticity.isotropicElasticity`), Modified Cam-Clay yield surface,
    convexity of the elastic domain, exponential preconsolidation hardening ODE, Fréchet gradient
    and associative plastic flow, KKT return-mapping complementarity, critical-state / dilative /
    compactive regimes, equivalent shear strain (`Elasticity.vonMisesStrain`), harmonic and
    half-sine strip-footing loading profiles with exact impulse, and joint intended-domain
    consistency witnesses for Examples 1–3.
- **Not formalized (empirical computational experiments)**:
  - The large-scale MPI numerical PDE time-stepping runs (20,000–100,000 material points) and
    empirical waveform/contour comparisons against finite-element reference solutions in
    Sections 4.2–4.4 are computational simulations rather than mathematical theorems and are not
    executed numerically in Lean.
- **Statement notes**: Six statement and notational notes regarding the source preprint
  (`arXiv:2103.12259v1`) are documented in `## Formalization Notes` together with compiling Lean
  counterexamples (where applicable) and sharp amended theorems.

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2103_12259` and are re-exported by
`Papers/arxiv_2103_12259.lean`.

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. (1)–(13)) | `Papers/arxiv_2103_12259/KinematicsBase.lean` | Mixture density, bond kinematics, shape tensor $\boldsymbol{K}$, nonlocal gradients, Darcy law, correspondence states |
| Section 2.2 (Eqs. (14)–(21), (25)–(28)) | `Papers/arxiv_2103_12259/StabilizationCore.lean` | Nonuniform states $\underline{\boldsymbol{\mathcal{R}}}^s, \underline{\mathcal{R}}^w$, zero-energy modes, stabilization energies, variational derivatives |
| Section 2.2 (Eqs. (22)–(24), (29)–(33)) | `Papers/arxiv_2103_12259/NonlocalKinematics.lean` | Proportional weights $\underline{\beta}, \underline{\lambda}$, simplified stabilized states and balance laws, first-variation counterexamples, sharp quadratic positivity |
| Section 2.3 (Eqs. (34)–(52)) | `Papers/arxiv_2103_12259/StabilizationParameters.lean` | 3D spherical integrals, $C_{3d} = 18 K^e / (\pi \delta^4)$, directional fluid dissipation integral, $K_{p,3d} = 6 k_w / (\pi \delta^4)$ |
| Sections 3.1–3.2 (Eqs. (53)–(72)) | `Papers/arxiv_2103_12259/DiscreteScheme.lean` | Meshfree discretization, 3D cubic lattice, discrete conservation, Newmark updates, Jury unconditional stability, coupled Newton solver |
| Section 3.3 | `Papers/arxiv_2103_12259/DiscreteTangents.lean` | Global Newmark Fréchet tangents, local nodal tangent blocks, Algorithm 1 assembly equivalence |
| Section 3.4 | `Papers/arxiv_2103_12259/DiscreteLinearization.lean` | Exact Fréchet linearizations and nodal directional derivatives of correspondence solid and fluid operators |
| Sections 3.3–3.4 (formalization notes witnesses) | `Papers/arxiv_2103_12259/DiscreteCounterexamples.lean` | Concrete 3D cubic-lattice (`Fin 3 → Fin 5`) counterexamples for Section 3.3–3.4 discrepancies |
| Section 4.1 | `Papers/arxiv_2103_12259/ConstitutiveModels.lean` | Isotropic elastic tensor, Modified Cam-Clay yield function, convexity, hardening ODE, flow gradient, KKT complementarity, volumetric regimes |
| Sections 4.2–4.4 | `Papers/arxiv_2103_12259/BenchmarkValidation.lean` | Equivalent shear strain, harmonic and strip pulse loads, benchmark parameters, joint intended-domain witnesses for Examples 1–3 |
| Top-level export | `Papers/arxiv_2103_12259.lean` | Re-exports all ten modules |

# Superintegrability on 3D Constant-Curvature Spaces (`arXiv:2109.03716`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2109_03716`) of Cariñena, Rañada, and Santander's study of
superintegrable oscillator-related and Kepler-related Hamiltonian systems on the 3-sphere
$S^3_\kappa$ ($\kappa > 0$), Euclidean space $\mathbb{E}^3$ ($\kappa = 0$), and hyperbolic space
$H^3_\kappa$ ($\kappa < 0$).

## Formalization Notes

The following five statement and formula discrepancies were identified in the compiled LaTeX source
`S3H3JPa21v54n365201CRS.tex` (`arXiv:2109.03716`, submitted
`2021-09-08`, published in *J. Phys. A: Math. Theor.* vol. 54, 36, 365201 (2021); compiled lines
1–1812). Each item includes the exact source location, a counterexample proven on canonical carriers
satisfying the paper's standing assumptions, and the corrected statement proved in Lean 4 under
standard Lean axioms.

### 1. Hyperbolic harmonic oscillator well depth omits $\alpha^2 / 2$ (Section 3.1, line 534)

- **Source text** (`S3H3JPa21v54n365201CRS.tex:534`, ``):
  > The hyperbolic potential $V_\kappa$, $\kappa < 0$, is a well with finite depth since
  > $\lim_{r\to\infty} V_\kappa = 1/|\kappa|$.
- **Note**: For $V_\kappa(r) = \frac{1}{2}\alpha^2 \mathrm{Tan}_\kappa^2(r)$ (defined in Eq. (1), lines 524–525, with $\mathrm{Tan}_\kappa(r) = \tanh(\sqrt{-\kappa}\,r)/\sqrt{-\kappa}$ for $\kappa < 0$), $\lim_{r\to\infty} \tanh(\sqrt{-\kappa}\,r) = 1$, so the limiting depth is $\alpha^2 / (2|\kappa|)$, not $1/|\kappa|$. (When $\alpha = \sqrt{2}$ the two coincide, whereas for general $\alpha$, e.g. $\alpha = 1$ as in Fig. 1, the factor $\alpha^2 / 2$ is missing.)
- **Counterexample**: `HarmonicOscillator.oscPotential_atTop_ne_inv_abs` proves at $\kappa = -1$ and $\alpha = 1$ (matching Fig. 1's $\alpha = 1$ parameter choice) that `¬ Tendsto (oscPotential (-1) 1) atTop (𝓝 (1 / |-1|))`.
- **Corrected theorem**: `HarmonicOscillator.tendsto_oscPotential_atTop_of_neg` proves for every $\kappa < 0$ and $\alpha \in \mathbb{R}$ that `Tendsto (oscPotential κ α) atTop (𝓝 (α ^ 2 / (2 * |κ|)))`.

### 2. Missing factor $\alpha$ in $\mathrm{Im}(M_{i\kappa} M_{j\kappa}^*)$ (Section 3.1, line 598)

- **Source text** (`S3H3JPa21v54n365201CRS.tex:598`, ``):
  > The imaginary parts $\Im(M_{i\kappa}M_{j\kappa}^*)$, $i\ne j$, are related to the components
  > $J_k$, $k=1,2,3$, of the angular momentum, $\Im(M_{i\kappa}M_{j\kappa}^*)=\epsilon_{ijk}J_k$.
- **Note**: Directly expanding the definitions of $M_{j\kappa}$ (lines 544–549) gives $M_{1\kappa}M_{2\kappa}^* = K_{12\kappa} + i\alpha J_3$, $M_{2\kappa}M_{3\kappa}^* = K_{23\kappa} + i\alpha J_1$, and $M_{3\kappa}M_{1\kappa}^* = K_{31\kappa} + i\alpha J_2$ (as correctly written three lines earlier in lines 594–596). Line 598 omits the coupling constant $\alpha$ from the right-hand side.
- **Counterexample**: `HarmonicOscillator.oscComplexM1_mul_conj_M2_im_ne_angMomJ3` exhibits a regular phase-space point $z \in \mathrm{regularHemisphereOpen}(1)$ at $\kappa = 1$, $\alpha = 2$ with `(oscComplexM1 1 2 z * starRingEnd ℂ (oscComplexM2 1 2 z)).im ≠ angMomJ3 z`.
- **Corrected theorem**: `HarmonicOscillator.oscComplexM1_mul_conj_oscComplexM2` (and cyclic counterparts `oscComplexM2_mul_conj_oscComplexM3`, `oscComplexM3_mul_conj_oscComplexM1`) proves `oscComplexM1 κ α z * starRingEnd ℂ (oscComplexM2 κ α z) = Complex.ofReal (oscK12 κ α z) + Complex.I * Complex.ofReal (α * angMomJ3 z)` on `IsRegularHemisphere κ z`.

### 3. Sign of $dN_{j\kappa}/dt$ in Proposition 5 (Section 4.2, lines 1065–1067)

- **Source text** (`S3H3JPa21v54n365201CRS.tex:1056-1069`, ``):
  > $$\frac{d}{dt}\,N_{1\kappa} = -\, {\rm i}\sqrt{2 k_1}\, \lambda_{1\kappa}\,N_{1\kappa} \,,\quad \frac{d}{dt}\,N_{2\kappa} = -\, {\rm i}\sqrt{2 k_2}\, \lambda_{2\kappa}\,N_{2\kappa} \,,\quad \frac{d}{dt}\,N_{3\kappa} = -\, {\rm i}\sqrt{2 k_3}\, \lambda_{3\kappa}\,N_{3\kappa} \,.$$
- **Note**: Using the paper's Hamiltonian evolution convention $dF/dt = \{F, H\}$ (matching Section 3.1 lines 553–562 for $M_{j\kappa}$ and Section 4.2 lines 1039–1047), the coupled Poisson brackets are $\{R_{j\kappa}, H_{K123}\} = -2 k_j \lambda_{j\kappa}\,(p_r \mathrm{Sin}_\kappa(r)/x_{j\kappa})$ and $\{p_r \mathrm{Sin}_\kappa(r)/x_{j\kappa}, H_{K123}\} = +\lambda_{j\kappa} R_{j\kappa}$ with $\lambda_{j\kappa} = 1/x_{j\kappa}^2$. Consequently, for $N_{j\kappa} = R_{j\kappa} + i\sqrt{2 k_j}\,(p_r \mathrm{Sin}_\kappa(r)/x_{j\kappa})$ with $k_j \ge 0$,
  $$\{N_{j\kappa}, H_{K123}\} = -2 k_j \lambda_{j\kappa}\frac{p_r \mathrm{Sin}_\kappa(r)}{x_{j\kappa}} + i\sqrt{2 k_j}\,\lambda_{j\kappa} R_{j\kappa} = +i\sqrt{2 k_j}\,\lambda_{j\kappa}\,N_{j\kappa},$$
  carrying a $+$ sign rather than $-$. (The conservation consequence $\frac{d}{dt}|N_{j\kappa}|^2 = 0$ in lines 1070–1085 still holds because $(+i c) + (-i c) = 0$.)
- **Counterexample**: `KeplerNonlinearSuper.keplerNLComplexN1_pbComplex_neg_sign_ne` proves at the open-octant point `z = mkPhase (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) 1 0 0 ∈ regularOctantOpen 1` with $\kappa = 1$, $k = 1$, $k_1 = 1/2$, $k_2 = k_3 = 0$ that `pbComplex (keplerNLComplexN1 1 1 (1 / 2) 0 0) (keplerNLHamiltonian 1 1 (1 / 2) 0 0) z` differs from `-Complex.I * Complex.ofReal (Real.sqrt (2 * (1 / 2)) * (1 / xCurv 1 z ^ 2)) * keplerNLComplexN1 1 1 (1 / 2) 0 0 z`.
- **Corrected theorems**: `KeplerNonlinearSuper.pbComplex_keplerNLComplexN1`, `pbComplex_keplerNLComplexN2`, and `pbComplex_keplerNLComplexN3` prove the $+i \sqrt{2 k_j}\,\lambda_{j\kappa}\,N_{j\kappa}$ identity on `IsRegularOctant κ z` whenever $0 \le k_j$.

### 4. Metric differential typo `dr²` for `dρ²` in $\rho = \mathrm{Sin}_\kappa(r)$ coordinates (Section 7 / Appendix II, line 1294)

- **Source text** (`S3H3JPa21v54n365201CRS.tex:1294`):
  > $$ds_\kappa^2 = \frac{dr^2}{1 - \kappa \rho^2} + \rho^2\,d\theta^2 + \rho^2\sin^2\theta\,d\phi^2$$
- **Note**: Under $\rho = \mathrm{Sin}_\kappa(r)$, $d\rho = \mathrm{Cos}_\kappa(r)\,dr$ and $\mathrm{Cos}_\kappa^2(r) = 1 - \kappa \rho^2$, so $dr^2 = d\rho^2 / (1 - \kappa\rho^2)$. Line 1294 writes $dr^2$ instead of $d\rho^2$ in the numerator (whereas the kinetic Lagrangian on line 1298 immediately following it correctly uses $v_\rho^2 / (1 - \kappa\rho^2)$).
- **Counterexample**: `AppendixCoordinates.appendixII_item1_literal_dr_ne` proves at $\kappa = 1$, $r = \pi/4 \in \mathrm{radialHemisphere}(1)$ ($\rho = \sqrt{2}/2$), and unit radial tangent vector $v_r = 1$ that the literal coefficient `1 ^ 2 / (1 - 1 * TauCeti.curvatureSine 1 (Real.pi / 4) ^ 2) ≠ (1 : ℝ) ^ 2` (it equals $2$ rather than $1$).
- **Corrected theorem**: `AppendixCoordinates.rhoMetric_pullback` proves that pulling back `rhoMetric κ` (with radial term $d\rho^2 / (1 - \kappa\rho^2)$) along `rhoCoordMap κ` reproduces the geodesic polar metric `dr² + Sin_κ(r)² dθ² + Sin_κ(r)² sin²θ dφ²` wherever $\mathrm{Cos}_\kappa(r) \ne 0$.

### 5. Coordinate symbol typos `dρ²` and `ρ²` in Higgs $R = \mathrm{Tan}_\kappa(r)$ coordinates (Section 7 / Appendix II, lines 1317–1318)

- **Source text** (`S3H3JPa21v54n365201CRS.tex:1317-1318`):
  > $$ds_\kappa^2 = \frac{d\rho^2}{(1 + \kappa R^2)^2} + \frac{R^2\,d\theta^2}{(1 + \kappa R^2)} + \frac{\rho^2}{(1 + \kappa R^2)}\sin^2\theta\,d\phi^2$$
- **Note**: Under the Higgs transformation $(r, \theta, \phi) \mapsto (R, \theta, \phi)$ with $R = \mathrm{Tan}_\kappa(r)$, both $d\rho^2$ in the first term and $\rho^2$ in the third term should be $dR^2$ and $R^2$ respectively (as correctly written in the kinetic Lagrangian on lines 1322–1323 immediately below).
- **Counterexample**: `AppendixCoordinates.appendixII_item2_literal_rho_ne` proves at $\kappa = 1$ and $r = \pi/4 \in \mathrm{radialHemisphere}(1)$ ($\rho = \mathrm{Sin}_1(\pi/4)$, $R = \mathrm{Tan}_1(\pi/4) = 1$) that both the literal radial pullback coefficient `(dρ)² / (1 + κ R²)² ≠ 1` (it equals $1/8$ rather than $1$) and the literal azimuthal coefficient `ρ² / (1 + κ R²) ≠ Sin_1(r)²` (it equals $1/4$ rather than $1/2$).
- **Corrected theorem**: `AppendixCoordinates.higgsMetric_pullback` proves that pulling back `higgsMetric κ` (with $dR^2 / (1 + \kappa R^2)^2$ and $R^2 \sin^2\theta\,d\phi^2 / (1 + \kappa R^2)$) along `higgsCoordMap κ` reproduces the geodesic polar metric wherever $\mathrm{Cos}_\kappa(r) \ne 0$.

## Source & Attribution

- **Title**: *Superintegrability on the 3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere $S^3$ and on the Hyperbolic space $H^3$*
- **Author(s)**: Jose F. Cariñena, Manuel F. Rañada, Mariano Santander
- **Copyright**: Copyright © 2021 Jose F. Cariñena, Manuel F. Rañada, Mariano Santander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03716 (`arXiv:2109.03716v1`); J. Phys. A : Math. Theor. vol. 54, 36, 365201 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Axioms**: Every theorem in `Papers/arxiv_2109_03716/` is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.
- **Compiled source coverage**: Formalized from `S3H3JPa21v54n365201CRS.tex` (compiled lines 1–1812 of `arXiv:2109.03716`, submitted `2021-09-08`, published in *J. Phys. A: Math. Theor.* vol. 54, 36, 365201 (2021)). Every compiled section (Sections 1–5, Appendix I / Section 6, Appendix II / Section 7, and the qualitative potential asymptotics/orderings accompanying Figures 1–2) is formalized. (The standalone PDF plot files `Fig1S3H3HarmOsc.pdf` and `Fig2S3H3Kepler.pdf` referenced in `` and `` are not present in the staged source bundle; all analytic potential properties discussed in Sections 3.1, 4.1, and the figure captions are formalized directly.)
- **Formalization notes**: Five literal discrepancies in the compiled TeX (hyperbolic oscillator well depth in Section 3.1, missing factor $\alpha$ in Section 3.1, sign of $dN_{j\kappa}/dt$ in Proposition 5 of Section 4.2, and two differential/coordinate typos in Appendix II metric displays) are proved false by explicit genuine-carrier counterexamples and replaced by amended theorems; see `## Formalization Notes`.

## Canonical Carriers & Architecture

All constructions and theorems live inside `namespace Papers.arxiv_2109_03716` and are built directly on upstream `TauCeti` and `Mathlib` interfaces:

- **Curvature-dependent trigonometry**: `TauCeti.curvatureSine` ($\mathrm{Sin}_\kappa$), `TauCeti.curvatureCosine` ($\mathrm{Cos}_\kappa$), `TauCeti.curvatureCotangent` ($\mathrm{Ctg}_\kappa$), and `curvatureTangent` ($\mathrm{Tan}_\kappa(r) = \mathrm{Sin}_\kappa(r) / \mathrm{Cos}_\kappa(r)$).
- **Riemannian & Lagrangian mechanics**: `EuclideanSpace ℝ (Fin 3)` for 3D geodesic spherical coordinates $(r, \theta, \phi)$, `TauCeti.kineticLagrangian`, `TauCeti.noetherCharge`, and `TauCeti.eulerLagrange_kineticLagrangian_iff`.
- **Symplectic phase space & integrability**: `PhaseSpace := ConfigSpace × ConfigSpace` (`T*ℝ³`) with `TauCeti.stdSymplecticForm`, `TauCeti.SmoothTwoForm.poissonBracket`, `TauCeti.SmoothTwoForm.IsFirstIntegral`, `TauCeti.SmoothTwoForm.IsIntegrableSystem`, `TauCeti.IsRegularPoint`, and `IsMaximallySuperintegrableOn` on canonical `TopologicalSpace.Opens PhaseSpace` domains (`regularSphericalOpen κ`, `regularHemisphereOpen κ`, `regularOctantOpen κ`, `regularOsc112Open κ`).

## Section-to-Module Mapping

| Paper Section / Result | Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella (`Papers.arxiv_2109_03716`) | [`Papers/arxiv_2109_03716.lean`](Papers/arxiv_2109_03716/) | Re-exports all 19 leaf modules |
| Sec 2 (``): $\mathrm{Tan}_\kappa$, limits, asymptotics | [`CurvatureTrig.lean`](Papers/arxiv_2109_03716/CurvatureTrig.lean) | `curvatureTangent`, `one_add_mul_curvatureTangent_sq`, `tendsto_curvatureTangent_zero`, `tendsto_oscillatorPotential_atTop_of_neg` |
| Sec 1–4: 6D phase space, `pb`, `pbComplex`, regular loci, functional independence | [`PhaseSpace.lean`](Papers/arxiv_2109_03716/PhaseSpace.lean) | `PhaseSpace`, `IsRegularSpherical`, `IsRegularHemisphere`, `IsRegularOctant`, `octantWitness`, `pb`, `pbComplex`, `IsFunctionallyIndependentAt` |
| Sec 1–4: Open symplectic manifold, fiberwise polynomial Jacobian criterion, superintegrability | [`SymplecticIntegrability.lean`](Papers/arxiv_2109_03716/SymplecticIntegrability.lean) | `openSympForm`, `isIntegrableSystem_openSympForm`, `HasFiberPolyFDeriv`, `dense_isRegularPoint_of_fiber_poly`, `IsMaximallySuperintegrableOn` |
| Sec 2, 2.1: Space-form metric, volume 3-form, Killing vector fields $(X_i, Y_i)$ | [`KillingFields.lean`](Papers/arxiv_2109_03716/KillingFields.lean) | `spaceFormMetric`, `volumeForm`, `killingX1`..`killingY3`, Lie brackets, Killing equations, `L_V Ω_κ = 0` |
| Sec 2.1–2.2: Kinetic Lagrangian, Noether Theorem, geodesic spray, Legendre pullback | [`GeodesicLagrangian.lean`](Papers/arxiv_2109_03716/GeodesicLagrangian.lean) | `geodesicLagrangian`, `lagrangianVariation_geodesicLagrangian_of_killing`, `velMomP1`..`velMomPJ3`, `geodesicSpray`, `eulerLagrange_geodesicLagrangian_iff_geodesicSpray` |
| Sec 2.2 (``): Noether momenta $(P_i, J_i)$ & curved coordinates $(x_\kappa, y_\kappa, z_\kappa)$ | [`NoetherMomenta.lean`](Papers/arxiv_2109_03716/NoetherMomenta.lean) | `legendreToPhase`, `geodesicHamiltonian`, `noetherP1`..`noetherP3`, `angMomJ1`..`angMomJ3`, `xCurv`..`zCurv`, `hasFiberPolyFDeriv_*` |
| Sec 2.2: Lie–Poisson anti-homomorphism, full Poisson algebra, geodesic integrability | [`PoissonAlgebra.lean`](Papers/arxiv_2109_03716/PoissonAlgebra.lean) | `hamiltonianVectorField_pb_eq_neg_mlieBracket`, `pb_noetherP*`, `pb_angMomJ*`, `isIntegrableSystem_geodesic` |
| Sec 3.1 (``, ``, Fig 1): Curved harmonic oscillator | [`HarmonicOscillator.lean`](Papers/arxiv_2109_03716/HarmonicOscillator.lean) | `oscPotential`, `oscHamiltonian`, `oscComplexM1`..`3`, `oscK11`..`oscK31`, `oscFradkin`, `isMaximallySuperintegrableOn_oscillator`, `exists_oscillator_five_independent`, Sec 3.1 formalization notes counterexamples |
| Sec 6 (Appendix I): Algebraic properties `(i)`–`(vi)` of `[K_{ijκ}]` | [`FradkinMatrix.lean`](Papers/arxiv_2109_03716/FradkinMatrix.lean) | `trace_oscFradkin_add_angMom_sq`, `det_oscFradkin`, `mulVec_oscFradkin_angMom`, `xCurv_sq_oscK22_sub_oscK12_add_yCurv_sq_oscK11`, `oscK11_mul_oscK22_sub_oscK12_sq`, `curvCoordVec_dotProduct_mulVec_oscFradkin_*` |
| Sec 3.2 (``, ``): 3D Smorodinsky–Winternitz system | [`SmorodinskyWinternitz.lean`](Papers/arxiv_2109_03716/SmorodinskyWinternitz.lean), [`SmorodinskyWinternitzSuper.lean`](Papers/arxiv_2109_03716/SmorodinskyWinternitzSuper.lean) | `swHamiltonian`, `swKJ1`..`3`, `swK11`..`33`, `pb_swTriplet1_eq_zero`..`3`, `isIntegrableSystem_sw_angular`, `isMaximallySuperintegrableOn_sw`, `exists_sw_five_independent` |
| Sec 3.3 (``, ``): Curved `1:1:2` oscillator with nonlinear terms | [`Oscillator112.lean`](Papers/arxiv_2109_03716/Oscillator112.lean), [`Oscillator112Super.lean`](Papers/arxiv_2109_03716/Oscillator112Super.lean) | `regularOsc112Open`, `osc112Hamiltonian`, `osc112K3`, `osc112KJ3`, `osc112K12`, `osc112RL1`, `osc112RL2`, `isIntegrableSystem_osc112`, `isMaximallySuperintegrableOn_osc112`, `exists_osc112_five_independent` |
| Sec 4.1 (``, ``, Fig 2): Curved Kepler problem & Runge–Lenz algebra | [`KeplerProblem.lean`](Papers/arxiv_2109_03716/KeplerProblem.lean), [`KeplerSuperintegrability.lean`](Papers/arxiv_2109_03716/KeplerSuperintegrability.lean) | `keplerPotential`, `keplerHamiltonian`, `keplerRL1`..`3`, `pb_keplerRL1_keplerRL2`..`3`, `isIntegrableSystem_kepler`, `isMaximallySuperintegrableOn_kepler`, `exists_kepler_five_independent` |
| Sec 4.2 (``, ``, ``): Curved Kepler with nonlinear terms | [`KeplerNonlinear.lean`](Papers/arxiv_2109_03716/KeplerNonlinear.lean), [`KeplerNonlinearRungeLenz.lean`](Papers/arxiv_2109_03716/KeplerNonlinearRungeLenz.lean), [`KeplerNonlinearSuper.lean`](Papers/arxiv_2109_03716/KeplerNonlinearSuper.lean) | `keplerNLHamiltonian`, `isIntegrableSystem_keplerNL_1`..`3`, `keplerNLR1`..`3`, `keplerNLRad1`..`3`, `keplerNLComplexN1`..`3`, `pbComplex_keplerNLComplexN1`..`3` (`+i` repair & counterexample), `keplerNLKR1`..`3`, `isMaximallySuperintegrableOn_keplerNL_1`..`3`, `exists_keplerNL_five_independent` |
| Sec 7 (Appendix II): Alternative radial coordinate formalisms (`ρ = Sin_κ(r)`, `R = Tan_κ(r)`) | [`AppendixCoordinates.lean`](Papers/arxiv_2109_03716/AppendixCoordinates.lean) | `radialHemisphere`, `rhoCoordMap`, `rhoMetric_pullback`, `rhoKeplerLagrangian_pullback`, `higgsCoordMap`, `higgsMetric_pullback`, `higgsKeplerLagrangian_pullback`, Appendix II counterexamples |

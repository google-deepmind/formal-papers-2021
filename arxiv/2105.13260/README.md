# Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions* (`arXiv:2105.13260v2`).

## Source & Attribution

- **Title**: *Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions*
- **Author(s)**: Marcus Khuri, Gilbert Weinstein, Sumio Yamada
- **Copyright**: Copyright © 2021 Marcus Khuri, Gilbert Weinstein, Sumio Yamada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13260 (`arXiv:2105.13260v2`); DOI: https://doi.org/10.1103/PhysRevD.104.044063; Phys. Rev. D 104, 044063 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Source Version & Compiled Scope**: `Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`, compiled lines 1–1836, strictly excluding the commented-out subsection at lines 1504–1555 inside `\begin{comment}...\end{comment}`). All seven compiled figures (`fig1.pdf`–`fig7.pdf`) were inspected to confirm rod orderings and $(1,0)$ / $(0,1)$ rod structures.
- **Namespace & Axioms**: Every declaration lives strictly inside `namespace Papers.arxiv_2105_13260` and is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.
- **Canonical Shared Carriers**: Axisymmetric domain `meridionalHalfPlane`, radial/axial coordinate derivatives `partialRho` / `partialZ`, and `axisymmetricLaplacian` / `IsAxisymmetricHarmonicOn` / `harmonicOnNhd_axisymmetricScalarField_iff` are imported directly from `PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic` (`TauCeti.PDE`), alongside `Mathlib` bilinear forms, differential calculus, interval integrals, and the Intermediate Value Theorem.
- **Compiled Formula Discrepancies**: Five formula discrepancies in the compiled source (in Sections 5.1, 7.1, 7.3, 7.4, and 7.5) are verified with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Inventory

Root module: [`Papers/arxiv_2105_13260.lean`](Papers/arxiv_2105_13260/).

### Common Analytic & Potential Foundations

| Module | Contents |
| :--- | :--- |
| [`RodGreensFunctions.lean`](Papers/arxiv_2105_13260/RodGreensFunctions.lean) | Pole distance `poleDist`, ray and rod interval Green's functions (`zAxisGreen`, `lowerRayGreen`, `upperRayGreen`, `intervalGreen`), Euler identities, axisymmetric and 3D harmonicity |
| [`RodAsymptotics.lean`](Papers/arxiv_2105_13260/RodAsymptotics.lean) | Axis approach limits (`\eqref{ggg}`) and quantitative monopole & Euler bounds at spatial infinity in 4D polar and 5D Hopf polar coordinates |
| [`HalfBallExtension.lean`](Papers/arxiv_2105_13260/HalfBallExtension.lean) | Half-ball Lipschitz continuous extension across axis poles for functions with bounded partials, plus local $C^1$ pole and open-rod derivative bounds |
| [`QuadraturePrimitives.lean`](Papers/arxiv_2105_13260/QuadraturePrimitives.lean) | Symmetric bilinear quadrature fields (`quadFieldFst`, `quadFieldSnd`), closed-form two-pole primitive `rayPairQuad`, smoothness, axis limits, and spatial infinity decay |
| [`MultiRodPotentials.lean`](Papers/arxiv_2105_13260/MultiRodPotentials.lean) | General finite ray-combination potentials (`wp4RayComboU`/`Alpha`, `wp5RayComboU`/`V`/`Alpha`), exact nonlinear quadrature PDE proofs, and vanishing north/south semi-infinite axis defects |

### 4D Track (Sections 1, 2, 3, and 4)

| Module | Contents |
| :--- | :--- |
| [`WeylPapapetrouMetric4D.lean`](Papers/arxiv_2105_13260/WeylPapapetrouMetric4D.lean) | 4D metric `wp4Metric`, inverse, determinant, Lorentzian frame signature `(1, 3)`, Killing vectors `wp4KillingT` / `wp4KillingPhi`, $\bar{u}$-rewrite, and exact Hodge-star cancellation |
| [`WeylPapapetrou4D.lean`](Papers/arxiv_2105_13260/WeylPapapetrou4D.lean) | Christoffel symbols `wp4Christoffel`, Koszul identities, coordinate Ricci tensor `wp4Ricci` / `wp4RicciTensor`, quadrature integrability, and vacuum Einstein equivalence `IsWp4VacuumOn` |
| [`PoleExpansions4D.lean`](Papers/arxiv_2105_13260/PoleExpansions4D.lean) | Derivation of 4D horizon and NMS pole $\alpha$-expansions and uniform vertical-segment rod decay directly from `IsWp4VacuumOn` and $C^1$ renormalizations |
| [`SchwarzschildAndDefect4D.lean`](Papers/arxiv_2105_13260/SchwarzschildAndDefect4D.lean) | Logarithmic angle defect `HasWp4LogAngleDefectAt`, axis force `wp4AxisForce` (`\eqref{1}`, `\eqref{csingularity}`), signed-mass 4D Schwarzschild spacetime (`\eqref{2.16}`), and 4D Komar sphere integral |
| [`ConicalPropagation4D.lean`](Papers/arxiv_2105_13260/ConicalPropagation4D.lean) | Propagation of conical singularities across 4D horizon rods (`\eqref{horizonc}`) and NMS rods (`\eqref{horizonss}`), bundling Proposition `` |
| [`Superposition4D.lean`](Papers/arxiv_2105_13260/Superposition4D.lean) | General $N$-rod signed-mass configuration `SignedMassRod4D`, vacuum Ricci vanishing, unconditional interior axis defects, and propagation checks |
| [`KomarMass4D.lean`](Papers/arxiv_2105_13260/KomarMass4D.lean) | Superposition ADM/Komar mass `wp4SuperpositionMass` and spatial infinity convergence of both Hodge-star and $e^{2\alpha-\bar{u}}$-weighted 4D Komar sphere integrals |
| [`Balancing4D.lean`](Papers/arxiv_2105_13260/Balancing4D.lean) | Two-body strut force formula (``, Newtonian `ℓ → ∞` and `ℓ → 0⁺` limits, arbitrary ordered pairs), symmetric 3-body `(+, -, +)` (`m_ADM > 0`) & `(-, +, -)` (`m_ADM < 0`) balancing via IVT, and Theorem 1 (``) |

### 5D Track (Sections 1, 5, 6, and 7)

| Module | Contents |
| :--- | :--- |
| [`Metric5D.lean`](Papers/arxiv_2105_13260/Metric5D.lean) | 5D bi-axisymmetric metric `wp5Metric`, inverse, determinant, Lorentzian frame signature `(1, 4)`, orthogonal Killing fields, Hodge-star cancellation, and 5D quadrature integrability |
| [`WeylPapapetrou5D.lean`](Papers/arxiv_2105_13260/WeylPapapetrou5D.lean) | 5D Christoffel symbols, Koszul identities, Ricci tensor `wp5Ricci`, and equivalence with `IsWp5VacuumOn` |
| [`PoleExpansions5D.lean`](Papers/arxiv_2105_13260/PoleExpansions5D.lean) | Derivation of 5D corner, horizon-pole, and NMS-pole $\alpha$-expansions (Sections 6.1–6.5, `\eqref{1haudh}`, `\eqref{+++++}`, `\eqref{-----}`) and uniform vertical-segment rod decay directly from `IsWp5VacuumOn` and $C^1$ renormalizations |
| [`BlackHolesAndForce5D.lean`](Papers/arxiv_2105_13260/BlackHolesAndForce5D.lean) | `(1, 0)` and `(0, 1)` logarithmic angle defects (`\eqref{angdef}`), constancy along vacuum axes, Gauss–Bonnet stress-energy derivation of 5D strut force (``), and 5D multi-rod vacuum & semi-infinite axis regularity |
| [`KomarMass5D.lean`](Papers/arxiv_2105_13260/KomarMass5D.lean) | 5D Hopf polar map `wp5HopfPolar`, Minkowski Hodge-star discrepancy analysis, 5D Hopf Komar sphere integral `wp5KomarSphereIntegral`, and superposition ADM mass Lemma `` |
| [`SignedMassExamples5D.lean`](Papers/arxiv_2105_13260/SignedMassExamples5D.lean) | Signed-mass 5D Schwarzschild–Tangherlini coordinates (with Section 5.1 erratum counterexample & repair), spherical NMS blow-up, and Kaluza–Klein circle products |
| [`BlackRings5D.lean`](Papers/arxiv_2105_13260/BlackRings5D.lean) | Positive- and negative-mass 5D static black rings (``) with vacuum verification and strict nonvanishing interior axis defect `b₂ ≠ 0` |
| [`ConicalPropagation5D.lean`](Papers/arxiv_2105_13260/ConicalPropagation5D.lean) | Shared 5D vacuum quadrature helpers and conical defect propagation across corners (``) |
| [`HorizonPropagation5D.lean`](Papers/arxiv_2105_13260/HorizonPropagation5D.lean) | Conical defect propagation across spherical horizons (``) and ring horizons (``) |
| [`NMSPropagation5D.lean`](Papers/arxiv_2105_13260/NMSPropagation5D.lean) | Conical defect propagation across spherical NMS rods (``) and ring NMS rods (``) |
| [`MultiRodDefect5D.lean`](Papers/arxiv_2105_13260/MultiRodDefect5D.lean) | Unconditional evaluation of `(1, 0)` and `(0, 1)` interior axis defects for arbitrary finite 5D multi-rod superpositions |
| [`BalancingTwoBody5D.lean`](Papers/arxiv_2105_13260/BalancingTwoBody5D.lean) | Section 7.1 spherical horizon + spherical NMS balancing (`μ = 3 + 2√3`, zero ADM mass), two-like-mass obstruction (Eq. 7.15), and line 1311 sign discrepancy analysis |
| [`BalancingSaturn5D.lean`](Papers/arxiv_2105_13260/BalancingSaturn5D.lean) | Section 7.2 signed-mass black Saturn (ring NMS + spherical horizon) balanced configurations with positive, zero, and negative ADM mass |
| [`BalancingThreeBody5D.lean`](Papers/arxiv_2105_13260/BalancingThreeBody5D.lean) | Section 7.3 symmetric three-sphere balancing (`μ = 2 + √5`, positive ADM mass) and line 1500 denominator discrepancy analysis |
| [`Balancing5D.lean`](Papers/arxiv_2105_13260/Balancing5D.lean) | Section 7.4 ring horizon surrounded by spherical and ring NMSs with negative ADM mass (IVT proof and `\eqref{mu3}` discrepancy analysis) and Headline Theorem 2 (``) |

## Theorem Map

| Compiled Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1, Theorem 1 (``) | `thm_fourDim_signedMass_balancing` | `Balancing4D.lean` |
| Section 1, Theorem 2 (``) | `thm_fiveDim_signedMass_balancing` | `Balancing5D.lean` |
| Section 2.1, `\eqref{ggg}` & Green's functions | `isAxisymmetricHarmonicOn_intervalGreen`, `harmonicOnNhd_intervalGreen`, `tendsto_intervalGreen_sub_two_log_nhdsWithin_zero` | `RodGreensFunctions.lean`, `RodAsymptotics.lean` |
| Section 2.2, 4D metric, Einstein reduction & signed-mass Schwarzschild (``, ``) | `exists_lorentz_basis_wp4Quad`, `wp4RicciTensor_eq_zero_iff_isWp4VacuumOn`, `isWp4VacuumOn_wp4Schwarzschild`, `tendsto_wp4SchwarzschildU_nmsRod`, `tendsto_wp4SchwarzschildAlpha_nmsRod` | `WeylPapapetrouMetric4D.lean`, `WeylPapapetrou4D.lean`, `SchwarzschildAndDefect4D.lean` |
| Section 3, Proposition `` (``) | `conical_propagation_horizon_4D`, `conical_propagation_nms_4D`, `conical_propagation_4D` | `ConicalPropagation4D.lean` |
| Section 4, general 4D superposition | `isWp4VacuumOn_wp4Superposition`, `wp4RicciTensor_wp4Superposition_eq_zero`, `hasWp4LogAngleDefectAt_wp4Superposition` | `Superposition4D.lean` |
| Section 4.1, Proposition `` (``, `ℓ → ∞`, `ℓ → 0⁺`) | `wp4AxisForce_twoBody`, `wp4AxisForce_twoBody_ne_zero`, `wp4AxisForce_twoBody_pos`, `wp4AxisForce_twoBody_neg`, `tendsto_sq_mul_wp4AxisForce_twoBody_atTop`, `tendsto_wp4AxisForce_twoBody_nhdsWithin_zero` | `Balancing4D.lean` |
| Section 4.2, 3-body 4D balancing (``) | `threeBodySymmRods4D_defect_eq_log`, `exists_balanced_threeBody_posADM_4D`, `exists_balanced_threeBody_negADM_4D` | `Balancing4D.lean` |
| Section 4.3, 4D ADM/Komar mass Lemma (lines 765–771) | `wp4SuperpositionMass_eq_half_rod_diff`, `tendsto_wp4KomarMassHodgeAtRadius_superposition`, `tendsto_wp4KomarMassAtRadius_superposition` | `KomarMass4D.lean` |
| Section 5, 5D metric, Einstein reduction, ``, `` | `exists_lorentz_basis_wp5Quad`, `wp5Ricci_eq_zero_iff_vacuum`, `hasWp5LogAngleDefect10At_of_vacuum`, `tendsto_wp5GaussBonnetDefect`, `wp5AxisForce10_ne_of_ne` | `Metric5D.lean`, `WeylPapapetrou5D.lean`, `BlackHolesAndForce5D.lean` |
| Section 5.1, signed-mass Schwarzschild–Tangherlini (``) | `st5Hopf_u_eq`, `st5Hopf_v_repaired_middle_eq`, `st5Hopf_v_eq`, `isWp5VacuumOn_negST5`, `tendsto_negST5U_sub_two_log_nms`, `tendsto_negST5V_sub_two_log_nms`, `tendsto_negST5Alpha_sub_log_nms` | `SignedMassExamples5D.lean` |
| Section 5.2, signed-mass static black ring & KK product (``) | `isWp5VacuumOn_posBlackRing`, `hasWp5LogAngleDefect01At_posBlackRing_middle`, `isWp5VacuumOn_negBlackRing`, `hasWp5LogAngleDefect01At_negBlackRing_middle`, `isWp5VacuumOn_const_v_iff`, `isWp5VacuumOn_negSchwarzschild4D_kk` | `BlackRings5D.lean`, `SignedMassExamples5D.lean` |
| Section 6.1, Proposition `` (``) | `wp5_defect_diff_across_corner` | `ConicalPropagation5D.lean` |
| Section 6.2, Proposition `` (``) | `wp5_defect_diff_across_sphericalHorizon` | `HorizonPropagation5D.lean` |
| Section 6.3, Proposition `` (``) | `wp5_defect_diff_across_ringHorizon_10`, `wp5_defect_diff_across_ringHorizon_01` | `HorizonPropagation5D.lean` |
| Section 6.4, Proposition `` | `wp5_defect_diff_across_sphericalNMS` | `NMSPropagation5D.lean` |
| Section 6.5, Proposition `` | `wp5_defect_diff_across_ringNMS_10`, `wp5_defect_diff_across_ringNMS_01` | `NMSPropagation5D.lean` |
| Section 7, general 5D multi-rod superposition & interior defects | `isWp5VacuumOn_wp5RayCombo`, `hasWp5LogAngleDefect10At_wp5RayCombo`, `hasWp5LogAngleDefect01At_wp5RayCombo` | `BlackHolesAndForce5D.lean`, `MultiRodDefect5D.lean` |
| Section 7.1, two signed spherical masses (Eq. 7.15) | `twoSphere5D_balanced`, `twoSphere5D_balanced_zero_mass`, `twoLikeSphericalMasses5D_defectDiff_pos`, `twoHorizonSpheres5D_unbalanced`, `twoNMSSpheres5D_unbalanced` | `BalancingTwoBody5D.lean` |
| Section 7.2, signed-mass black Saturn | `negBlackSaturn5D_balanced`, `negBlackSaturn5D_balanced_pos_mass`, `negBlackSaturn5D_balanced_zero_mass`, `negBlackSaturn5D_balanced_neg_mass` | `BalancingSaturn5D.lean` |
| Section 7.3, two spherical horizons + spherical NMS | `threeSphere5D_balanced`, `threeSphere5D_balanced_pos_mass` | `BalancingThreeBody5D.lean` |
| Section 7.4, ring horizon + spherical & ring NMS | `ringThree5D_balanced_exists_neg_mass`, `tendsto_wp5KomarSphereIntegral_ringThree5D` | `Balancing5D.lean` |
| Section 7.5, 5D ADM/Komar mass Lemma `` | `tendsto_wp5KomarSphereIntegral_superposition`, `wp5SuperpositionMassFormula` | `KomarMass5D.lean` |

## Formalization Notes

This document records the compiled mathematical statement and formula discrepancies identified while formalizing `Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`, compiled lines 1–1836 excluding lines 1504–1555 inside `\begin{comment}...\end{comment}`). Each item below includes a compiling Lean counterexample satisfying all standing assumptions of the source text, together with the repaired Lean result.

### 1. Section 5.1 (line 827) — Denominator shift $\mu/4$ vs $\mu/2$ in positive-mass Schwarzschild–Tangherlini $v$

- **Compiled source statement**: In Section 5.1 (``, line 827), the middle expression for the potential $v$ of the positive-mass 5D Schwarzschild–Tangherlini solution prints
  $$v = \log\left(\frac{\frac{1}{2}\rho^2}{\sqrt{\rho^2 + (z + \mu/4)^2} - (z + \mu/4)}\right) = G_{\{z < -\mu/2\}} - \log 2.$$
- **Discrepancy**: For $\mu > 0$, $\bar{r}^2 > \mu$, and $\bar{\theta} \in (0, \pi/2)$, the Weyl–Papapetrou coordinate change gives $\rho^2 + (z + \mu/2)^2 = (\bar{r}^2 - \mu/2 + \frac{\mu}{2}\cos 2\bar{\theta})^2$, so the middle denominator must use $z + \mu/2$ rather than $z + \mu/4$ to match both $\log(\rho^2 / (4(\bar{r}^2 - \mu)\sin^2\bar{\theta}))$ and $G_{\{z < -\mu/2\}} - \log 2$.
- **Lean counterexample**: `st5Hopf_v_printed_quarter_counterexample` in [`SignedMassExamples5D.lean`](Papers/arxiv_2105_13260/SignedMassExamples5D.lean) proves at $\mu = 1$ ($m = 3\pi/4$), $\bar{r} = 2$ ($\bar{r}^2 = 4 > \mu$), and $\bar{\theta} = \pi/4$ that the printed $\mu/4$ expression strictly differs from $G_{\{z < -\mu/2\}}(\rho, z) - \log 2$.
- **Verified repair**: `st5Hopf_v_repaired_middle_eq` and `st5Hopf_v_eq` in [`SignedMassExamples5D.lean`](Papers/arxiv_2105_13260/SignedMassExamples5D.lean) prove the exact equality using $z + \mu/2$.

### 2. Section 7.1 (line 1311) — Sign of $(z - n_2)$ in the two-sphere potential $v$

- **Compiled source statement**: In Section 7.1 (line 1311), the formula for $v = G_{\Gamma_2} + G_{\Gamma_4 \cup \Gamma_s^2}$ prints
  $$v = \log\left[\frac{r_{S_1} + (z - s_1)}{r_C + (z - c)}\right] + \log\left(r_{N_2} - (z - n_2)\right).$$
- **Discrepancy**: By line 237, $G_{\{z < n_2\}} = \log(r_{N_2} + (z - n_2))$, whereas $\log(r_{N_2} - (z - n_2)) = -G_{\{z > n_2\}} + 2\log\rho$, which blows up as $2\log\rho$ on $\Gamma_1, \Gamma_2, \Gamma_3$ and remains bounded on $\Gamma_4 \cup \Gamma_s^2$. Subsequent computations in Section 7.1 (lines 1330, 1348, and 1358) all use the correct expression $G_{\{z < n_2\}} = \log(r_{N_2} + (z - n_2))$.
- **Lean counterexample**: `twoSphere5D_printed_lowerRay_counterexample` in [`BalancingTwoBody5D.lean`](Papers/arxiv_2105_13260/BalancingTwoBody5D.lean) proves at $(\rho, z) = (1, n_2 + 1) \in \mathrm{meridionalHalfPlane}$ that $\log(\sqrt{\rho^2 + (z - n_2)^2} - (z - n_2)) \neq G_{\{z < n_2\}}(\rho, z)$.
- **Verified repair**: `twoSphere5D_repaired_lowerRay_eq` and `twoSphere5DV_eq` in [`BalancingTwoBody5D.lean`](Papers/arxiv_2105_13260/BalancingTwoBody5D.lean) establish the potential using $r_{N_2} + (z - n_2)$.

### 3. Section 7.3 (line 1500) — Denominator factor $(1 + \mu_1)$ vs $(1 + \mu_2)$ in $b_1 - b_2$

- **Compiled source statement**: In Section 7.3 (line 1500), after substituting $\ell_2 = \ell_3 = \ell$, $m_1 = m_3 = \mu_1 \ell$, and $|m_2| = \mu_2 \ell$ into `\eqref{4623891}`, the logarithmic angle defect difference is printed as
  $$b_1 - b_2 = \frac{1}{2}\log\left[\frac{4(1+\mu_1+\mu_2)^4(1+2\mu_1+2\mu_2)}{(1+2\mu_1)^2(1+2\mu_2)^2(1+\mu_1)(1+2\mu_1+\mu_2)}\right].$$
- **Discrepancy**: In `\eqref{4623891}` (line 1492), the denominator factor $\ell_2 + \ell_3 + 2|m_2|$ becomes $2\ell(1 + \mu_2)$ rather than $2\ell(1 + \mu_1)$, so after cancelling $2$ against the numerator factor $8$ the denominator contains $(1 + \mu_2)$ in place of $(1 + \mu_1)$. Since the balancing argument in Section 7.3 immediately specializes to $\mu_1 = \mu_2$, where the two factors agree, the balanced existence result is unaffected.
- **Lean counterexample**: `threeSphere5D_gamma2_symm_printed_counterexample` in [`BalancingThreeBody5D.lean`](Papers/arxiv_2105_13260/BalancingThreeBody5D.lean) verifies that the printed expression differs from the exact quotient at $\mu_1 = 1$, $\mu_2 = 2$.
- **Verified repair**: `threeSphere5D_gamma2_symm_repaired` and `hasWp5LogAngleDefect01At_threeSphere5D_gamma2` in [`BalancingThreeBody5D.lean`](Papers/arxiv_2105_13260/BalancingThreeBody5D.lean) establish the exact formula with $(1 + \mu_2)$.

### 4. Section 7.4 (`\eqref{mu3}`, line 1656) — Coefficient $-4$ vs $-2$ in solving $I = III$ for $\mu_3$

- **Compiled source statement**: In Section 7.4 (`\eqref{mu3}`, line 1656), the explicit solution of $I(\mu_1, \mu_2) = III(\mu_2, \mu_3)$ is printed as
  $$\mu_3 = \frac{(1+2\mu_1)^2 - 4(1+2\mu_1) - 4\mu_2}{4(1+2\mu_1) + 4\mu_2} > 0.$$
- **Discrepancy**: Equating $I = \frac{(1+2\mu_1+2\mu_2)^2}{(1+2\mu_2)(1+2\mu_1)^2}$ and $III = \frac{1+2\mu_2+2\mu_3}{(1+2\mu_2)(1+2\mu_3)}$ clears denominators to $2\mu_2 (1 + 2\mu_2) [ (4(1 + 2\mu_1) + 4\mu_2)\mu_3 - ((1 + 2\mu_1)^2 - 2(1 + 2\mu_1) - 2\mu_2) ] = 0$. The printed numerator subtracts $4(1 + 2\mu_1) + 4\mu_2$ instead of $2(1 + 2\mu_1) + 2\mu_2$, so the printed $\mu_3$ never satisfies $I = III$. Notice that with the repaired formula, any choice of $\mu_1(\tau) = \frac{1}{2} + \sqrt{1 + \tau + \varepsilon^2}$ with $1 + 2\mu_1 > 2 + \mu_2$ yields $\mu_3 > 0$, and the intermediate-value existence of a balanced negative-mass configuration holds cleanly.
- **Lean counterexample**: `ringThree5D_mu3_printed_counterexample_all` in [`Balancing5D.lean`](Papers/arxiv_2105_13260/Balancing5D.lean) proves that for **all** $\mu_1, \mu_2 > 0$ making the printed expression positive, $I(\mu_1, \mu_2) \neq III(\mu_2, \mu_3^{\mathrm{printed}})$, with explicit numerical witness `ringThree5D_mu3_printed_counterexample` at $\mu_1 = 2$, $\mu_2 = 1$ ($\mu_3^{\mathrm{printed}} = 1/24 > 0$, $I \neq III$).
- **Verified repair**: `ringThree5D_mu3_repaired_iff` proves the exact equivalence with $-2$ in the numerator, and `ringThree5D_balanced_exists_neg_mass` in [`Balancing5D.lean`](Papers/arxiv_2105_13260/Balancing5D.lean) constructs a balanced negative-ADM-mass configuration via `intermediate_value_Icc` at $\mu_1 = 3/2$ and $\mu_2 \in [1/2, 1]$.

### 5. Section 7.5 (`\eqref{polarform1}`, line 1698, and line 1700) — Extraneous factor $e^{2\alpha - U}$ in the 5D Hodge dual $\star d\xi$

- **Compiled source statement**: In Section 7.5 (``, `\eqref{polarform1}`, lines 1698–1700), the 3-form $\star d\xi$ for $\xi = -e^{-U}\,dt$ is printed as
  $$\star d\xi = \rho e^{2\alpha - U}(-U_\rho\,dz\wedge d\phi\wedge d\psi + U_z\,d\rho\wedge d\phi\wedge d\psi) = U_r e^{2\alpha - U} r^3 \sin(2\theta)\,d\theta\wedge d\phi\wedge d\psi,$$
  and line 1700 asserts that $|\nabla(2\alpha - U)| = O(r^{-1})$ yields an asymptotic factor $1 + O(r^{-1})$ in the integrand.
- **Discrepancy**: For the diagonal 5D Weyl–Papapetrou metric $g = -e^{-U}dt^2 + e^u d\phi^2 + e^v d\psi^2 + e^{2\alpha}(d\rho^2 + dz^2)$ with $\sqrt{-\det g} = \rho e^{2\alpha}$, raising the indices of $d\xi = -e^{-U}(U_\rho\,dt\wedge d\rho + U_z\,dt\wedge dz)$ inside the Lorentzian Hodge star multiplies by $(-g^{00}) g^{\rho\rho} = e^{U - 2\alpha}$, cancelling $e^{2\alpha - U}$ identically (`sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U` in [`Metric5D.lean`](Papers/arxiv_2105_13260/Metric5D.lean)). Moreover, in 5D Hopf polar coordinates $(\rho, z) = (r^2\sin 2\theta, r^2\cos 2\theta)$, $e^{2\alpha - U}$ does **not** approach $1$ as $r \to \infty$: even on flat 5D Minkowski spacetime ($u = G_{\{z>0\}} - \log 2$, $v = G_{\{z<0\}} - \log 2$, $\alpha = -\frac{1}{2}\log r_0 - \log 2$), one has $2\alpha - U = -\log(r^2)$, so $e^{2\alpha - U} = 1/r^2 \to 0$ (which would make the uncancelled integral vanish for every configuration).
- **Lean counterexample**: `isWp5VacuumOn_minkowski5D`, `exp_two_alpha_sub_U_minkowski5D_eq`, and `tendsto_exp_two_alpha_sub_U_minkowski5D_zero` in [`KomarMass5D.lean`](Papers/arxiv_2105_13260/KomarMass5D.lean) prove that the Hopf-normalized flat 5D Minkowski triple solves the 5D static vacuum equations on `meridionalHalfPlane` while $e^{2\alpha - U}(r^2\sin 2\theta, r^2\cos 2\theta) = 1/r^2 \to 0 \neq 1$.
- **Verified repair**: Using the exact Hodge-star cancellation `sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U`, $\star d\xi|_{S^3_r} = U_r r^3 \sin(2\theta)\,d\theta\wedge d\phi\wedge d\psi$ (`wp5KomarSphereIntegral`), from which `tendsto_wp5KomarSphereIntegral_superposition` and `wp5SuperpositionMassFormula` in [`KomarMass5D.lean`](Papers/arxiv_2105_13260/KomarMass5D.lean) recover Lemma `` unconditionally.

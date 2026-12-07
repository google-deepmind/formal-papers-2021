# A Null Infinity Layer for Wave Scattering (`arXiv:2111.14217`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering*
(`arXiv:2111.14217`).

## Formalization Notes

Source: Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering*, `arXiv:2111.14217`
(`helmholtz.tex`).

During formalization in Lean 4, nine typographical or algebraic discrepancies were noted in
displayed equations of `arXiv:2111.14217`. Each item below records the compiled TeX location, the
mathematical comparison, the repaired declaration proved in `namespace Papers.arxiv_2111_14217`,
and a compiling Lean counterexample verified under the paper's standing assumptions.

1. **Sign of the imaginary term in the spatially compactified 1D dispersion relation**
   (`helmholtz.tex`, Subsec. 2.2, Eq. `(eq:divergent_dispersion)`, line 158):
   - *Printed formula*: For $\cos^2 \rho \, \xi^2 + 2 i \cos \rho \sin \rho \, \xi - k^2 / \cos^2 \rho = 0$,
     line 158 writes $\xi_\pm = \pm \sqrt{k^2 / \cos^4 \rho - \tan^2 \rho} \mp i \tan \rho$, giving
     $+ i \tan \rho$ on the $\xi_-$ branch.
   - *Amended statement*: Completing the square yields $-i \tan \rho$ on both branches,
     $\xi_\pm = \pm \sqrt{k^2 / \cos^4 \rho - \tan^2 \rho} - i \tan \rho$, formalized as
     `compactDispersionRoot` and verified in `compactDispersionPoly_eq_zero_iff`
     (`SimpleCompactification.lean`).
   - *Counterexample*: `erratum_divergent_dispersion_counterexample` (`SimpleCompactification.lean`)
     verifies at $k = 1$ and $\rho = \pi / 4 \in [0, \pi / 2)$ that
     $-\sqrt{1 / \cos^4(\pi / 4) - \tan^2(\pi / 4)} + i \tan(\pi / 4)$ is not a root of
     `compactDispersionPoly 1 (π / 4)`.

2. **Factor of $2$ in the transformed 1D incoming dispersion root**
   (`helmholtz.tex`, Subsec. 2.2, Eq. `(eq:incoming)`, line 165):
   - *Printed formula*: For $(k - \xi)^2 \sin^2 \rho + i \sin(2\rho)(k - \xi) + (k^2 - \xi^2) = 0$,
     line 165 writes $\xi_- = -(k(1 + \sin^2 \rho) + 2 i \sin(2\rho)) / \cos^2 \rho$.
   - *Amended statement*: Factoring out $(k - \xi)$ leaves
     $\cos^2 \rho \, \xi + k(1 + \sin^2 \rho) + i \sin(2\rho) = 0$, so the incoming root is
     $\xi_- = -(k(1 + \sin^2 \rho) + i \sin(2\rho)) / \cos^2 \rho$ (with imaginary part
     $-2 \tan \rho = -\sin(2\rho) / \cos^2 \rho$), formalized as `transformedIncomingRoot` and
     verified in `transformedDispersionPoly_eq_zero_iff` (`SimpleCompactification.lean`).
   - *Counterexample*: `erratum_incoming_dispersion_counterexample` (`SimpleCompactification.lean`)
     verifies at $k = 1$ and $\rho = \pi / 4 \in (0, \pi / 2)$ that the expression with
     $2 i \sin(2\rho)$ in the numerator is not a root of `transformedDispersionPoly 1 (π / 4)`.

3. **Misplaced LaTeX closing brace on the Step (ii) inhomogeneous source term**
   (`helmholtz.tex`, Sec. 3, Step (ii) unnumbered display, line 191):
   - *Printed formula*: Line 191 typesets the right-hand side after dividing by $e^{i k h}$ as
     `F r^{\tfrac{d-1}{2} e^{-\iu k h}}`, placing $e^{-i k h}$ inside the exponent of $r$.
   - *Amended statement*: Dividing $F r^{(d-1)/2}$ by $e^{i k h(r)}$ multiplies by $e^{-i k h(r)}$,
     giving $F r^{(d-1)/2} e^{-i k h(r)}$ (consistent with Step (iii) Eq. `(eq:hyp_general)` on
     line 215), proved in `step2HelmholtzOp_phaseRescale` (`NullInfinityCompactification.lean`).
   - *Counterexample*: `erratum_step2_rhs_exponent_counterexample`
     (`NullInfinityCompactification.lean`) verifies at $d = 2$ ($n = 1$), $k = 1$, $h = \mathrm{id}$,
     and $r = \pi > 0$ that $\pi^{\frac{1}{2} e^{-i \pi}} \ne \pi^{1/2} e^{-i \pi}$ and that the
     phase-rescaled Helmholtz identity fails with the nested-exponent expression for
     $U(t, \omega) = t^{-1/2} e^{i t}$.

4. **Exponent of $\sin \rho$ in $G g^2$ for the trigonometric compactification**
   (`helmholtz.tex`, Subsec. 3.1, line 224):
   - *Printed formula*: For $g(\rho) = \tan \rho$ and $G(\rho) = \cos^2 \rho$ on $[0, \pi / 2)$,
     line 224 writes $G g^2 = \sin \rho$.
   - *Amended statement*: $\cos^2 \rho \cdot \tan^2 \rho = \sin^2 \rho$ (which likewise tends to
     $1$ as $\rho \to (\pi / 2)^-$), proved in `tanMetricFactor_mul_tan_sq` and
     `tendsto_tanMetricFactor_mul_tan_sq` (`VariableCoefficients.lean`).
   - *Counterexample*: `erratum_tan_Gg_sq_counterexample` (`VariableCoefficients.lean`) verifies at
     $\rho = \pi / 6 \in (0, \pi / 2)$ that `tanMetricFactor (π / 6) * (Real.tan (π / 6)) ^ 2`
     ($= 1 / 4$) differs from `Real.sin (π / 6)` ($= 1 / 2$).

5. **Missing square on $\Omega(\rho)$ in the rational hyperboloidal boost formula**
   (`helmholtz.tex`, Subsec. 3.1, Eq. `(eq:h)`, line 231):
   - *Printed formula*: For $g(\rho) = \rho / (1 - \rho)$, $G(\rho) = (1 - \rho)^2$,
     $\Omega(\rho) = 1 - \rho$, and $h(\rho) = g(\rho) - \rho / K$, line 231 writes
     $H(\rho) \equiv G(\rho) \frac{dh(\rho)}{d\rho} = 1 - \frac{\Omega(\rho)}{K}$.
   - *Amended statement*: Since $h'(\rho) = (1 - \rho)^{-2} - 1 / K$, multiplying by
     $G(\rho) = (1 - \rho)^2 = \Omega(\rho)^2$ yields $H(\rho) = 1 - \Omega(\rho)^2 / K$ (matching
     the coefficient used in Eq. `(eq:hyp_specific)` on lines 236–237), formalized as `nicBoost` and
     proved in `nicMetricFactor_mul_deriv_nicHeight_eq_nicBoost`
     (`NullInfinityCompactification.lean`).
   - *Counterexample*: `erratum_nicBoost_exponent_counterexample` (`VariableCoefficients.lean`)
     verifies at $K = 1 > 0$ and $\rho = 1 / 2 \in (0, 1)$ that
     $G(1/2) h'(1/2) = 3 / 4 \ne 1 / 2 = 1 - \Omega(1/2) / 1$.

6. **Coefficient of $H_\rho a$ in the compactified variable-coefficient 1D Helmholtz equation**
   (`helmholtz.tex`, Subsec. 3.2, unnumbered display, line 248):
   - *Printed formula*: Under $u(\rho) = e^{-i h(x)} U(x)$ with $x = 1 / \rho$ and $H(x) = h'(x)$,
     line 248 writes the zeroth-order bracket as
     $\left[\frac{c - a H^2}{\rho^2} + i H \frac{b}{\rho^2} + H_\rho a\right] u = 0$.
   - *Amended statement*: Differentiating $U_x = -\rho^2 u_\rho + i H u$ with respect to $x = 1/\rho$
     gives $e^{-i h} U_{xx} = \rho^4 u_{\rho\rho} + (2 \rho^3 - 2 i \rho^2 H) u_\rho + (-H^2 - i \rho^2 H_\rho) u$;
     after multiplying by $a$ and dividing by $\rho^2$, the last term in the bracket is
     $-i H_\rho a$ rather than $+ H_\rho a$, formalized in `varCoeffCompactOp` and proved in
     `varCoeffCompactOp_varCoeffRescale` (`VariableCoefficients.lean`).
   - *Counterexample*: `erratum_varCoeff_Hrho_counterexample` (`VariableCoefficients.lean`) exhibits
     smooth coefficients $a(x) = 1$, $b(x) = 0$, $h(x) = x + 1/x$, $H(x) = 1 - 1/x^2$,
     $c(x) = H(x)^2 - 2 i / x^3$, and exact solution $U(x) = e^{i(x + 1/x)}$ on $(0, \infty)$
     satisfying $b = O(x^{-2})$ and $c - a H^2 = O(x^{-2})$ as $x \to +\infty$, for which the
     printed left-hand side at $\rho = 1$ evaluates to $-2 - 2 i \ne 0$.

7. **Sign of $R$ in the height function recovering the undamped PAL plane wave**
   (`helmholtz.tex`, Subsec. 4.1, line 301):
   - *Printed statement*: Line 301 states that the undamped ($\sigma = 0$) PAL plane wave
     $U_{\mathrm{PAL}}|_{\sigma=0}(\rho) = e^{i k R}$ is recovered from
     $u_{\mathrm{NIL}}(\rho) = e^{-i k h(\rho)} e^{i k g(\rho)}$ by setting $h(\rho) = g(\rho) + R$.
   - *Amended statement*: Setting $h(\rho) = g(\rho) + R$ gives $e^{-i k R}$
     (`nilWave_add_interface`), whereas setting $h(\rho) = g(\rho) - R$ gives $e^{i k R} = U_{\mathrm{PAL}}|_{\sigma=0}(\rho)$
     (`nilWave_sub_interface`, `NullInfinityLayer.lean`).
   - *Counterexample*: `erratum_nilWave_add_ne_palWave` and `erratum_nilWave_add_ne_palWave_nilMap`
     (`NullInfinityLayer.lean`) verify at $k = 1$, $R = \pi / 2$, $S = \pi$, and
     $\rho = 3\pi / 4 \in (R, S)$ with $g = \mathrm{nilMap}\ (\pi/2)\ \pi\ 1$ that
     $h(\rho) = g(\rho) + R$ yields $-i \ne i = U_{\mathrm{PAL}}(\rho)$.

8. **Omitted $1 / r$ factor on $U_r$ in the 2D angular-mode radial Helmholtz equation**
   (`helmholtz.tex`, Subsec. 5.1.1, line 360):
   - *Printed formula*: Setting $d = 2$ and $F = 0$ in Eq. `(eq:helm_sph)` and separating
     $U(r, \theta) = \sum_m U_m(r) e^{i m \theta}$, line 360 writes
     $U_{rr} + U_r + (k^2 - m^2 / r^2) U = 0$.
   - *Amended statement*: Since $\frac{d - 1}{r} = \frac{1}{r}$ for $d = 2$, the radial mode
     equation is $U_{rr} + \frac{1}{r} U_r + (k^2 - m^2 / r^2) U = 0$ (consistent with the
     compactified equation `(eq:hyp_2d)` on line 365 and Hankel mode $H_m^{(1)}(k r)$ on line 373),
     formalized as `radialHelmholtz2DOp` and proved in `polarHelmholtz2DOp_angularMode` and
     `radialHelmholtz2DOp_hankelH1Int` (`ModalExamples.lean`).
   - *Counterexample*: `erratum_radial_mode_2d_counterexample` (`ModalExamples.lean`) verifies for
     the paper's single-mode solution $U(r) = H_0^{(1)}(r)$ ($k = 1$, $m = 0$) at $r = 2 > 0$ that
     `radialHelmholtz2DOp 1 0 (Complex.hankelH1Int 0) 2 = 0` whereas
     $U_{rr}(2) + U_r(2) + U(2) \ne 0$.

9. **Subscript typo $H_j^{(1)}$ for $H_m^{(1)}$ in the cylinder scattering coefficient**
   (`helmholtz.tex`, Subsec. 5.1.2, unnumbered display, line 411):
   - *Printed formula*: Line 410–411 writes
     $c_m = \frac{1}{H_m^{(1)}(k R_0)} \frac{1}{2\pi} \int_{-\pi}^{\pi} -e^{i k R_0 \cos\theta} e^{-i m \theta}\,d\theta = -\frac{i^m J_m(k R_0)}{H_j^{(1)}(k R_0)}$
     with free subscript $j$ in the denominator.
   - *Amended statement*: Evaluating the Jacobi–Anger Fourier integral gives denominator index $m$,
     $c_m = -i^m J_m(k R_0) / H_m^{(1)}(k R_0)$, formalized as `cylinderCoeff` and proved equal to
     the boundary Fourier integral in `cylinderCoeff_eq_fourierIntegral` (`CylinderHelmholtz.lean`).
   - *Counterexample*: `erratum_cylinderCoeff_index_counterexample` (`CylinderHelmholtz.lean`)
     verifies at $k = 1$, $R_0 = 1$, $m = 0$, and $j = 1$ that both `cylinderCoeff 1 1 0` and the
     $m = 0$ boundary Fourier integral are strictly unequal to $-i^0 J_0(1) / H_1^{(1)}(1)$.

## Source & Attribution

- **Title**: *A Null Infinity Layer for Wave Scattering*
- **Author(s)**: Anıl Zenginoğlu
- **Copyright**: Copyright © 2026 Anıl Zenginoğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14217 (`arXiv:2111.14217v1`); DOI: https://doi.org/10.1137/25m1760404; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All analytical definitions, coordinate mappings, operator
  pullbacks and conjugations, dispersion relations, asymptotic boost and variable-coefficient
  fall-off conditions, $C^n$ layer-interface matching conditions, PML/PAL/NIL plane-wave
  comparisons, and exact 1D/2D modal and circular-cylinder scattering solutions across Sections 1–5
  of `helmholtz.tex` (`arXiv:2111.14217`), including the domain
  geometry of Figure 1 and the exact analytical wavefields plotted in Figures 2, 4, and 5.
- **Numerical benchmark boundary**: Empirical finite-difference and Chebyshev spectral-collocation
  discretization error curves in Figures 3 and 6 (and prose commentary on numerical solver
  efficiency in Section 5 and Section 6) report numerical experiments rather than analytical
  theorems and are outside the scope of this formalization.
- **Canonical shared carriers**: Euclidean domains and the Euclidean Laplacian
  `InnerProductSpace.laplacian` (`Mathlib`), the Riemannian Laplace–Beltrami operator
  `TauCeti.Manifold.laplaceBeltrami` on unit spheres `Metric.sphere 0 1` (`TauCeti`) with polar
  decomposition `TauCeti.laplacian_polar_decomp` (`PaperLib`), and integer-order Bessel and
  Hankel functions `Real.besselJ`, `Real.besselYInt`, `Complex.hankelH1Int`, and
  `Complex.hankelH2Int` (`PaperLib`, extended in
  `PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.IntegerOrder` with uniform large-argument
  Hankel remainders and super-exponential modal decay bounds).

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2111_14217` and are exported
by `Papers/arxiv_2111_14217.lean`:

| Module | Source Coverage (`helmholtz.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `SimpleCompactification.lean` | Sec. 1 (lines 67–106), Sec. 2, 2.1, 2.2 (lines 108–169) | 1D Helmholtz & Sommerfeld operators, $r = \tan \rho$ compactification, hyperboloidal time $\tau = t - (\tan \rho - \rho)$, behavioral boundary condition at $\rho = \pi / 2$, and exact roots & modulus comparisons for compactified and transformed dispersion relations |
| `NullInfinityCompactification.lean` | Sec. 1 (`(eq:helm)`) & Sec. 3 (lines 171–240) | Exterior Euclidean Helmholtz operator & $d$-dimensional Sommerfeld condition, spherical polar decomposition (`euclideanHelmholtzOp_eq_sphericalHelmholtzOp`), Steps (i)–(iii) radial/phase/spatial rescalings (`nicGeneralOp_nicGeneralRescale`), boost conditions (`IsValidBoost`), 3D spherical wave $e^{ikr}/r$, and rational hyperboloidal operator (`nicSpecificOp`) |
| `VariableCoefficients.lean` | Subsec. 3.1 & 3.2 (lines 219–252) | Outer-boundary coefficient regularity criteria, trigonometric & rational boost/metric identities (`isValidBoost_simpleHeight_arctan`, `isValidBoost_nicHeight_nicInvMap`), and 1D variable-coefficient compactification $x = 1 / \rho$ (`varCoeffCompactOp_varCoeffRescale`, `isBigO_varCoeff_coeffs_of_falloff`) |
| `NullInfinityLayer.lean` | Sec. 4, Fig. 1 & Subsec. 4.1 (lines 254–304) | Annular domain partition (`annularLayerSetup`), piecewise Heaviside layer mapping `nilMap` with $C^n$ matching and vanishing derivatives of order $2 \le m \le n$ at $\rho = R$ (`contDiffAt_nilMap_interface`, `iteratedDeriv_nilMap_interface`), and PML/PAL/NIL plane-wave damping vs. radiative recovery |
| `ModalExamples.lean` | Subsec. 5.1 & 5.1.1, Figs. 2 & 4 (lines 306–397) | 1D plane-wave exterior BVP and $K$-scaled hyperboloidal BVP (`outgoingPlaneWave1D_div_solves_nic1DBVP`), 2D single-mode polar Hankel PDE (`nic2DModeOp_nic2DHankelMode`), behavioral boundary relation at $\rho = 1$ (`nic2DModeOp_at_one_eq_zero_iff`), and null-infinity evaluation (`tendsto_nic2DHankelMode_one`) |
| `CylinderHelmholtz.lean` | Subsec. 5.1.1–5.1.2 (lines 371–381, 400–418) | Failure of 2D Sommerfeld condition for $e^{ikr\cos\theta}$ (`not_tendsto_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi`), Jacobi–Anger Fourier integral for `cylinderCoeff`, and convergence, Dirichlet BC, exterior 2D polar Helmholtz PDE, 2D Sommerfeld condition, and far-field limit of `cylinderScattered` |
| `CylinderCompactification.lean` | Subsec. 5.1.2 & Fig. 5 (lines 400–455) | 2D cylinder scattering in NIC (`cylinderNIC`) and NIL (`cylinderNIL`) coordinates: interior agreement with `cylinderScattered` on $[R_0, R]$, $C^2$ smoothness at $\rho = R$ (`contDiffAt_cylinderNIL_interface`), compactified exterior PDEs, and null-infinity limits (`tendsto_cylinderNIC_one`, `tendsto_cylinderNIL_outer`) |

Companion library prerequisites added in `PaperLib/`:

- `PaperLib/Analysis/SpecialFunctions/HankelHelmholtz/IntegerOrder.lean`: integer-order
  Weber–Hankel large-argument asymptotic remainder bounds ($O(x^{-3/2})$) and uniform modal ratio
  bounds for `Real.besselJ m r₀ * Complex.hankelH1Int m x / Complex.hankelH1Int m r₀` and its
  first two radial derivatives.

See `## Formalization Notes` for statement discrepancies identified during
formalization.

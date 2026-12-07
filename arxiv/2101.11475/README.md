# Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids (`arXiv:2101.11475v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, simplex boundary geometry, finite-volume and
least-squares reconstruction operators, wall-normal derivative estimators, truncation-error and
variance-filtering analyses, and laminar flat-plate similarity relations from Hiroaki Nishikawa's
preprint `arXiv:2101.11475v1`.

## Source & Attribution

- **Title**: *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids*
- **Author(s)**: Hiroaki Nishikawa
- **Copyright**: Copyright © 2021 Hiroaki Nishikawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11475 (`arXiv:2101.11475v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content vs. empirical CFD experiments**:
  - All mathematical formulas, geometric constructions, linear-exactness claims, skewness and
    step-length sensitivity relations, nodal-gradient averaging properties, Blasius similarity
    coordinate transformations, and compressible flat-plate skin-friction equations across
    **Section 2**, **Section 3 (Subsections 3.1–3.7)**, and **Section 4.1** are formalized on
    `Mathlib` inner product spaces, `EuclideanSpace ℝ (Fin d)`, `Affine.Simplex ℝ E d`, continuous
    affine maps `E →ᴬ[ℝ] W`, and Fréchet/Riesz derivatives (`fderiv ℝ`, `gradient`).
  - The empirical computational fluid dynamics plots in **Section 4.1** (Figure 4, computed on an
    externally generated 3,457-node adaptive mesh from NASA's `refine` tool and an external
    Navier–Stokes solver whose mesh coordinates and numerical flow solution are not included in the
    preprint archive) are empirical numerical demonstrations rather than formal theorems. To
    provide an explicit analytical counterpart on the paper's domain, `FlatPlate.lean` constructs
    concrete non-degenerate anisotropic skewed triangles on `EuclideanSpace ℝ (Fin 2)` over the
    flat plate $y = 0, x \in [0, 2]$ at $M_\infty = 0.15$, $Re_\infty = 10^6$, and $\eta = 0.5$,
    evaluating all seven Section 3 methods and proving both the skewness-induced failure of FD-I on
    affine fields and the cell-height-induced skin-friction jump of FD-I/FD-II versus common-step
    FD-III on quadratic no-slip boundary-layer profiles.
- **Source discrepancies**:
  - **Section 4.1, Eq. (4.3)**: A typographical exponent-sign discrepancy
    ($\overline{h} = \eta \sqrt{Re_\infty}$ printed for the $x_j = 1.0$ specialization of
    $\overline{h} = \eta \sqrt{x_j / Re_\infty}$, where evaluation at $x_j = 1.0$ gives
    $\eta / \sqrt{Re_\infty}$) is documented with a benchmark counterexample and repaired formula
    in [Formalization Notes](#formalization-notes) and `FlatPlate.lean`.
  - **Section 4.1, Eq. (4.4)**: An intermediate normal-stress factor-of-2 typo
    ($\tau_{xx} = \mu(\frac{2}{3} u_x - \frac{1}{3} v_y)$ instead of the Stokes compressible
    expression $\mu(\frac{4}{3} u_x - \frac{2}{3} v_y)$) does not affect the horizontal flat-plate
    skin-friction formula because $\hat{\mathbf{n}} = (0, 1)$ annihilates $\tau_{xx}$; both
    conventions and their equivalence on the flat plate are proved in `FlatPlate.lean` and noted
    in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| **§2 Finite-Volume Discretization** (Eqs. 2.1–2.3) | `Papers/arxiv_2101_11475/SimplexFVM.lean` | Simplex facet inward/outward unit normals (`unitInwardNormal`), positive centroid-to-facet normal distance $h_i / (d + 1)$, closed-simplex geometric conservation $\sum_k V_k \hat{\mathbf{n}}_k = 0$, finite-volume cell residual (`fvCellResidual`, `simplexFvResidual`), freestream preservation and conservative flux cancellation, centroid and 1D midpoint quadrature exactness (`apply_simplex_centroid`, `integral_lineMap_eq_midpoint`), weighted linear least-squares nodal gradients (`lsqObjective`, `lsqNormalMap`, `lsqRhs`) with variational optimality and affine uniqueness, and F-ANG linear state reconstruction (`faceAvgGrad`, `edgeFaceAvgGrad`, `fangLeftScalar`, `fangRightScalar`, `fangLeftState`, `fangRightState`) with affine exactness and zero jump. |
| **§3.1–3.3 Nodal, F-ANG & C-ANG Wall-Normal Derivatives** (Eqs. 3.1–3.3; §4.1 lines 488–494) | `Papers/arxiv_2101_11475/WallNormalGradients.lean` | Nodal (`nodalWallNormalDeriv`), face-averaged (`fangWallNormalDeriv`, `edgeFangWallNormalDeriv`, `simplexFangWallNormalDeriv`), cell-averaged (`cellAvgGrad`, `cangWallNormalDeriv`, `simplexCangWallNormalDeriv`), and general unit-sum weighted (`weightedAvgGrad`) wall-normal derivative formulas; convex decomposition between cell, face, and opposite-vertex gradients; linear exactness regardless of averaging weights; exact Pythagorean finite-stencil variance identity (`norm_faceAvgGrad_sq_eq`), strict $L^2$ noise reduction on non-constant fluctuations, alternating noise cancellation, and $1/(d+1) < 1/d \le 1$ variance-scaling hierarchy. |
| **§3.4–3.7 Finite-Difference I–III & Face-Area-Weighted Centroids** (Eqs. 3.4–3.9) | `Papers/arxiv_2101_11475/FiniteDifference.lean` | FD-I (`normalStepLength`, `wallProjectedPoint`, `fdOneWallNormalDeriv`, `simplexFdOneWallNormalDeriv`), orthogonal projection onto the boundary facet hyperplane, exact difference quotient at `wallProjectedPoint`, affine skewness error, and iff criterion `s.altitudeFoot i = s.faceOppositeCentroid i` for universal linear exactness; FD-II (`fdTwoPoint`, `fdTwoExtrapolatedVal`, `fdTwoWallNormalDeriv`, `simplexFdTwoWallNormalDeriv`) and unconditional linear exactness at the facet centroid; FD-III (`fdThreePoint`, `fdThreeExtrapolatedVal`, `fdThreeWallNormalDeriv`, `simplexFdThreeWallNormalDeriv`), specialization to FD-II, linear exactness for any $\overline{h} \neq 0$, and quadratic boundary-layer sensitivity comparison (`quadraticWallProfile`, `deriv_fdThreeQuadraticFormula_self`); face-area-weighted centroids (`faceAreaWeightedCentroid`, `simplexFaceAreaWeightedCentroid`, `fawcWallNormalDeriv`) with max-area normalization cancellation, $p = 0$ and equifacet reductions to `s.centroid`, convex-hull membership, and closed-form positive wall-normal height. |
| **§4.1 Laminar Flat Plate ($M_\infty = 0.15, Re_\infty = 10^6$)** (Eqs. 4.1–4.4) | `Papers/arxiv_2101_11475/FlatPlate.lean` | Free-stream and local Reynolds numbers (`reynoldsPerUnitLength`, `localReynolds`), Blasius similarity coordinate `blasiusEta`, parabolic step-length `fdThreeBlasiusHeight`, and $\eta$-invariance (`blasiusEta_fdThreeBlasiusHeight`); Eq. (4.3) discrepancy counterexample and repaired constant step-length `fdThreeConstHeightAtOne`; 2D flat-plate skin-friction formulas (`flatPlateStressRowPrinted`, `flatPlateStressRowStokes`, `skinFrictionFromStress`, `skinFrictionLsq`, `skinFrictionFd`) and no-slip impermeable-wall $\partial_x v = 0$ reconciliation; concrete 2D anisotropic skewed-triangle benchmark witnesses (`flatPlateTriLeft`, `flatPlateTriRight`). |
| **Umbrella Export** | `Papers/arxiv_2101_11475.lean` | Public re-export of all four modules for `Papers.arxiv_2101_11475`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2101_11475'
```

## Formalization Notes

Source: Hiroaki Nishikawa, *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive
Simplex-Element Grids*, `arXiv:2101.11475v1` (2021-01-27), https://arxiv.org/abs/2101.11475.

---

### 1. Typographical Exponent Sign in the Global Constant Step-Length Formula (Section 4.1, Eq. 4.3)

- **Compiled source location (`arXiv:2101.11475v1`)**: Section 4.1
  (``), `nishikawa_wall_normal_derivative_formulas.tex`, lines 439–453,
  Eqs. (4.2) and (4.3).
- **Statement discrepancy**: In Eq. (4.2) (line 442), the physical wall-normal step-length
  corresponding to a fixed normalized Blasius coordinate $\eta$ is derived from Eq. (4.1)
  ($\eta = \frac{y}{x}\sqrt{Re_x}$ with $Re_x = Re_\infty x$) as
  $$\overline{h}(x_j) = \eta \sqrt{\frac{x_j}{Re_\infty}}.$$
  Lines 449–453 then introduce a spatially uniform physical step-length via Eq. (4.3):
  $$\overline{h} = \eta \sqrt{Re_\infty},$$
  stating explicitly that this formula *"corresponds to using the estimated distance with
  $\eta = 0.5$ at $x_j = 1.0$ everywhere."* Substituting $x_j = 1.0$ into Eq. (4.2) gives
  $\overline{h}(1) = \eta \sqrt{1 / Re_\infty} = \eta / \sqrt{Re_\infty}$ rather than
  $\eta \sqrt{Re_\infty}$. Under the standing flow parameters of Section 4.1 ($\eta = 0.5$,
  $Re_\infty = 10^6$, flat plate $x \in [0, 2]$ at $x_j = 1.0$), Eq. (4.2) evaluates to
  $0.5 / \sqrt{10^6} = 5 \times 10^{-4}$ (`(2000 : ℝ)⁻¹`), whereas the printed expression in
  Eq. (4.3) evaluates to $0.5 \sqrt{10^6} = 500$ (differing by a factor of $Re_\infty = 10^6$).
  More generally, for $\eta \neq 0$ and $Re_\infty > 0$, $\eta \sqrt{1 / Re_\infty}$ and
  $\eta \sqrt{Re_\infty}$ agree if and only if $Re_\infty = 1$. (The numerical plot in Figure 4(f)
  closely matches Figure 4(e), confirming that the author's solver evaluated Eq. (4.2) at
  $x_j = 1.0$, i.e. $\eta / \sqrt{Re_\infty} = 5 \times 10^{-4}$, and that $\eta \sqrt{Re_\infty}$
  in Eq. (4.3) is a display-equation typographical slip.)
- **Formalized counterexample and repaired statement (`Papers/arxiv_2101_11475/FlatPlate.lean`)**:
  - `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_benchmark` (`= (2000 : ℝ)⁻¹`),
    `Papers.arxiv_2101_11475.fdThreePrintedConstHeight_benchmark` (`= 500`), and
    `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_benchmark_ne_printed`: verify on Section 4.1's
    standing parameters ($\eta = 1/2$, $Re_\infty = 10^6$, $x_j = 1$) that Eq. (4.2) at $x_j = 1$
    does not equal the printed expression in Eq. (4.3).
  - `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_one_eq_printed_iff`: characterizes coincidence
    for $\eta \neq 0$ and $Re_\infty > 0$ by $Re_\infty = 1$.
  - `Papers.arxiv_2101_11475.fdThreeConstHeightAtOne` and
    `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_one`: formalize the repaired constant step
    length $\overline{h} = \eta / \sqrt{Re_\infty}$ and prove
    `fdThreeBlasiusHeight η 1 Re_inf = fdThreeConstHeightAtOne η Re_inf` for all $\eta \in \mathbb{R}$
    and $Re_\infty \ge 0$.

---

### 2. Intermediate Normal-Stress Coefficient in the Viscous Stress Row (Section 4.1, Eq. 4.4)

- **Compiled source location (`arXiv:2101.11475v1`)**: Section 4.1
  (``), `nishikawa_wall_normal_derivative_formulas.tex`, lines 460–472,
  Eq. (4.4).
- **Statement note**: In the intermediate expression of Eq. (4.4) (line 467), the streamwise normal
  viscous stress component is printed as $\tau_{xx} = \mu \bigl(\frac{2}{3}\frac{\partial u}{\partial x}
  - \frac{1}{3}\frac{\partial v}{\partial y}\bigr)$ (half of the standard compressible Stokes
  normal stress $\tau_{xx} = 2\mu \frac{\partial u}{\partial x} - \frac{2}{3}\mu
  \bigl(\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y}\bigr) = \mu \bigl(\frac{4}{3}
  \frac{\partial u}{\partial x} - \frac{2}{3}\frac{\partial v}{\partial y}\bigr)$). Because the
  horizontal flat plate has unit inward normal $\hat{\mathbf{n}} = (0, 1)$, the $\tau_{xx}$ entry is
  multiplied by $0$ in the dot product $(\tau_{xx}, \tau_{xy}) \cdot \hat{\mathbf{n}}$, so the
  resulting wall skin-friction formula $C_{fx} = \mu \bigl(\frac{\partial u}{\partial y} +
  \frac{\partial v}{\partial x}\bigr)\frac{2}{M_\infty^2}$ in Eq. (4.4) is unaffected.
- **Formalized comparison (`Papers/arxiv_2101_11475/FlatPlate.lean`)**:
  - `Papers.arxiv_2101_11475.flatPlateStressRowPrinted` and
    `Papers.arxiv_2101_11475.flatPlateStressRowStokes` formalize both stress-row conventions, and
    `Papers.arxiv_2101_11475.flatPlateStressRowPrinted_eq_stokes_iff` characterizes when the two
    vectors coincide ($\mu = 0 \lor 2 u_x = v_y$).
  - `Papers.arxiv_2101_11475.skinFrictionFromStress_printed_flatPlate`,
    `Papers.arxiv_2101_11475.skinFrictionFromStress_stokes_flatPlate`, and
    `Papers.arxiv_2101_11475.skinFrictionFromStress_printed_eq_stokes_flatPlate` prove that both
    stress rows yield the identical horizontal flat-plate skin-friction formula
    `skinFrictionLsq μ M_inf u_y v_x`.

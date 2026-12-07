# Topology-preserving Scan-based Immersed Isogeometric Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Sai C. Divi, Clemens V. Verhoosel, Ferdinando Auricchio, Alessandro Reali, and
  E. Harald van Brummelen
- **Title**: *Topology-preserving Scan-based Immersed Isogeometric Analysis*
- **e-Print**: `arXiv:2106.12347v1` (2021-06-23)
- **Journal Reference**: *Computer Methods in Applied Mechanics and Engineering* 392 (2022),
  114648, DOI `10.1016/j.cma.2022.114648`

## Formalization Notes

- **Authors**: Sai C. Divi, Clemens V. Verhoosel, Ferdinando Auricchio, Alessandro Reali, and
  E. Harald van Brummelen
- **Title**: *Topology-preserving Scan-based Immersed Isogeometric Analysis*
- **Formalized version**: `arXiv:2106.12347v1` (2021-06-23; published in *Computer Methods in
  Applied Mechanics and Engineering* 392 (2022), 114648, DOI `10.1016/j.cma.2022.114648`)

This document records two mathematical statement discrepancies encountered when formalizing the
compiled LaTeX source of `arXiv:2106.12347v1`. Each item cites the exact compiled source location
in `arXiv:2106.12347v1`, explains the mathematical discrepancy, points to a compiling counterexample
on genuine carriers satisfying the paper's standing assumptions, and points to the amended theorem
proved under standard Lean axioms.

---

### 1. Three-Dimensional Region Euler Characteristic (`adaptive_segmentation.tex`, Eq. (19))

- **Compiled source location (`arXiv:2106.12347v1`)**: Section 3.1.2 ("Window image comparison",
  `chapters/adaptive_segmentation.tex`, lines 74–78, Eq. (19)).
- **Note**: In setting up the moving-window topology-comparison operator for
  two- and three-dimensional voxel images ($n_d \in \{2, 3\}$), Eq. (19) defines the Euler
  characteristic of each vertex-connected voxel region $R \in \mathcal{R}_V$ by
  $$\chi(R) = 1 - \#\mathcal{V}_R, \qquad \chi(V) = \sum_{R \in \mathcal{R}_V} (1 - \#\mathcal{V}_R),$$
  where $\#\mathcal{V}_R \in \mathbb{N}$ denotes the number of connected holes (voids) in $R$.
  While $\chi(R) = \beta_0(R) - \beta_1(R) = 1 - \beta_1(R)$ holds for every nonempty connected
  cubical region in $n_d = 2$ (where $\beta_k = 0$ for $k \ge 2$), in $n_d = 3$ the Euler–Poincaré
  formula for a 3D cubical complex is $\chi(R) = \beta_0(R) - \beta_1(R) + \beta_2(R)$ (since
  $\beta_3 = 0$ for proper subcomplexes of $\mathbb{R}^3$, and in general $\beta_0 - \beta_1 +
  \beta_2 - \beta_3$ on the abstract cubical chain complex). Enclosed three-dimensional cavities
  contribute $+\beta_2(R) \ge 0$ rather than $-\#\mathcal{V}_R$, so a connected 3D voxel region
  enclosing a cavity can have $\chi(R) \ge 2$, which cannot be written as $1 - k$ for any natural
  number $k \in \mathbb{N}$ (note that the cited Ohser–Mücklich monograph computes the intrinsic
  3D Euler characteristic via local $2 \times 2 \times 2$ bit-quad configurations, which agrees
  with the alternating Betti sum rather than $1 - \#\mathcal{V}_R$).
- **Lean counterexample**: `Papers.arxiv_2106_12347.VoxelTopology.hollowShell3D` in
  `Papers/arxiv_2106_12347/WindowTopology.lean` constructs the $3 \times 3 \times 3$ hollow voxel
  shell (`Finset.univ.erase center3D` on `VoxelIndex (fun _ : Fin 3 ↦ 3)`, $26$ voxels surrounding
  a single interior void voxel). It is a single nonempty vertex-connected region
  (`Papers.arxiv_2106_12347.VoxelTopology.connectedRegions_hollowShell3D`), yet its cubical Euler
  characteristic is `voxelEulerChar (fun _ : Fin 3 ↦ 3) hollowShell3D = 2`
  (`Papers.arxiv_2106_12347.VoxelTopology.voxelEulerChar_hollowShell3D`), refuting
  `χ = 1 - (k : ℤ)` for every `k : ℕ`
  (`Papers.arxiv_2106_12347.VoxelTopology.hollowShell3D_eulerChar_ne_one_sub`).
- **Amended Lean theorems**: `Papers.arxiv_2106_12347.VoxelTopology.voxelEulerChar` defines the
  Euler characteristic intrinsically via the cubical complex
  `Papers.arxiv_2106_12347.VoxelTopology.toCubicalComplex`; region additivity holds in all
  dimensions (`Papers.arxiv_2106_12347.VoxelTopology.voxelEulerChar_eq_sum_connectedRegions`),
  the planar formula $\chi = \beta_0 - \beta_1$ holds for $d = 2$
  (`Papers.arxiv_2106_12347.VoxelTopology.eulerChar_eq_bettiNumber_two`), and the alternating
  Betti identity $\chi = \beta_0 - \beta_1 + \beta_2 - \beta_3$ holds for $d = 3$
  (`Papers.arxiv_2106_12347.VoxelTopology.eulerChar_eq_bettiNumber_three` and
  `Papers.arxiv_2106_12347.VoxelTopology.hollowShell3D_betti_sum`).

---

### 2. Nitsche Pressure Boundary Coupling in Weak Stokes (`2Dstokes.tex`, Eq. (46b))

- **Compiled source location (`arXiv:2106.12347v1`)**: Section 5.2 ("Flow through a carotid artery:
  a Stokes flow problem", `chapters/2Dstokes.tex`, lines 17–33, Eq. (45) and subequation (46b)).
- **Note**: For the strong Stokes system (Eq. (44)) where the
  no-slip condition $\boldsymbol{u} = \boldsymbol{0}$ on the immersed wall
  $\Gamma_D = \partial\Omega \setminus \partial\mathcal{A}$ is imposed weakly by Nitsche's method
  (so trial and test velocities in $\boldsymbol{V}^h$ do not vanish on $\Gamma_D$), Eq. (46a)
  includes the viscous Nitsche boundary consistency and symmetry terms
  $-2\mu\langle \nabla^s \boldsymbol{u}^h \cdot \boldsymbol{n}, \boldsymbol{v}^h\rangle_{\Gamma_D}
  - 2\mu\langle \nabla^s \boldsymbol{v}^h \cdot \boldsymbol{n}, \boldsymbol{u}^h\rangle_{\Gamma_D}
  + \langle \mu\beta h^{-1}\boldsymbol{u}^h, \boldsymbol{v}^h\rangle_{\Gamma_D}$,
  while Eq. (46b) writes the velocity–pressure coupling form as the purely volumetric integral
  $$b(p^h, \boldsymbol{v}^h) := -(p^h, \mathrm{div}\,\boldsymbol{v}^h).$$
  Integrating $(-\nabla \cdot (2\mu\nabla^s\boldsymbol{u}) + \nabla p) \cdot \boldsymbol{v} = 0$ by
  parts over $\Omega$ produces the total Cauchy traction
  $-\int_{\partial\Omega} ((2\mu\nabla^s\boldsymbol{u} - p\boldsymbol{I})\boldsymbol{n}) \cdot
  \boldsymbol{v}\,\mathrm{d}S$; on $\Gamma_D$, where $\boldsymbol{v}$ is unconstrained in the
  normal direction, the pressure part $+\langle p, \boldsymbol{v} \cdot \boldsymbol{n}\rangle_{\Gamma_D}$
  does not vanish (as present in the cited Hoang *et al.* (2019) Nitsche Stokes formulation).
  Without $+\langle p^h, \boldsymbol{v}^h \cdot \boldsymbol{n}\rangle_{\Gamma_D}$ in $b$, smooth
  strong solutions of Eq. (44) fail variational consistency in Eq. (45).
- **Lean counterexample**:
  `Papers.arxiv_2106_12347.StabilizedStokes.not_stokesPaperCont_consistent_unitSquare` in
  `Papers/arxiv_2106_12347/StabilizedStokes.lean` embeds the open unit square
  `stokesUnitSquare = (0, 1)²` into the ambient box $\mathcal{A} = (0, 2) \times (-1, 2)$ with the
  paper's parameters $\mu = 1$, $\bar{p} = 1$, $\beta = 100$, $h = 1 / 32$, $\Gamma_0 = \emptyset$,
  $\Gamma_{\bar{p}} = \partial\Omega \cap \partial\mathcal{A} = \{0\} \times [0, 1]$, and
  $\Gamma_D = \partial\Omega \setminus \partial\mathcal{A}$. The hydrostatic strong solution
  $(\boldsymbol{u}_0, p_0) = (\boldsymbol{0}, 1)$ satisfies `IsStrongCarotidStokesOn` everywhere,
  yet against the smooth constant test velocity $\boldsymbol{v}(x) = \boldsymbol{e}_0$ the printed
  left-hand side `stokesNitscheContA + stokesPaperContB` evaluates to `0` while the right-hand side
  `stokesContL` evaluates to `1`.
- **Amended Lean theorems**: `Papers.arxiv_2106_12347.StabilizedStokes.stokesNitscheContB`
  augments the volumetric term $-(p, \mathrm{div}\,\boldsymbol{v})$ with the Nitsche boundary
  integral
  $+\int_{\partial^*\Omega \cap \Gamma_D} p\,(\boldsymbol{v} \cdot \boldsymbol{n})\,\mathrm{d}\mathcal{H}^{d-1}$,
  for which `Papers.arxiv_2106_12347.StabilizedStokes.stokesNitscheCont_consistent` and
  `Papers.arxiv_2106_12347.StabilizedStokes.stokesNitscheCont_consistent_unitSquare` prove exact
  variational consistency of both the momentum and continuity equations for all $C^2 \times C^1$
  strong solutions on bounded domains of locally finite perimeter.

## Source & Attribution

- **Title**: *Topology-preserving Scan-based Immersed Isogeometric Analysis*
- **Author(s)**: S. C. Divi, C. V. Verhoosel, F. Auricchio, A. Reali, E. H. van Brummelen
- **Copyright**: Copyright © 2021 S. C. Divi, C. V. Verhoosel, F. Auricchio, A. Reali, E. H. van Brummelen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12347 (`arXiv:2106.12347v1`); DOI: https://doi.org/10.1016/j.cma.2022.114648; *Computer Methods in Applied Mechanics and Engineering* 392 (2022), 114648
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, and benchmark in this formalization is proved in **Lean with standard
axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no imported `megatheorem` pillars
and no open-conjecture hypotheses.

The formalization covers all mathematical definitions, analytical derivations, variational
formulations, stability and error bounds, and analytical/discrete verification benchmarks across
Sections 2–5 of `arXiv:2106.12347v1`:

- **Formalized in full**:
  1. Multidimensional voxel grids, affine voxel maps, piecewise grayscale fields, and
     mass-preserving B-spline and truncated hierarchical B-spline (THB-spline) integral kernels and
     quasi-interpolants (Sections 2.1 and 3.2).
  2. Spatial and Fourier-domain B-spline smoothing analysis, exact B-spline convolution variance
     $\sigma = h\sqrt{(k + 1) / 6}$, Ortiz midpoint cosine-series and Gaussian-sum approximations,
     and Figure 4 feature-preservation vs. feature-loss thresholds (Section 2.2).
  3. Cubical-complex topology of binary voxel images, Euler–Poincaré Betti-number identities in 2D
     and 3D, moving-window neighborhoods, complement-invariant Euler-bucket comparison, outer-ring
     boundary-spillover masking, and concrete $5 \times 5$ window benchmarks (Sections 3.1 and 3.3).
  4. Immersed finite cell meshes (background, cut, interior-trimmed, boundary-trimmed, ghost, and
     skeleton facet meshes), restricted THB-spline finite element spaces, cellwise coordinate
     polynomial restriction, Céa quasi-optimality, cut-cell Strang variational-crime bounds,
     recursive octree bisectioning, decreasing Gauss–Legendre/midpoint quadrature schedules, and
     $O(4^{-\varrho_{\max}})$ quadrature error decay (Section 4).
  5. Strong and weak mixed-boundary linear elasticity, effective elastic modulus $\mathcal{Q}$,
     unit-square Lipschitz regularity and Korn coercivity, conforming Galerkin well-posedness, and
     analytical intact vs. pinched-off dual-strut stress-drop benchmarks (Section 5.1).
  6. Strong and Nitsche–ghost–skeleton stabilized mixed Stokes formulations, mass-flux conservation
     across single and bifurcating arterial outlets, Nitsche coercivity above $\beta > 4
     C_{\mathrm{tr}}$, Boffi–Brezzi–Fortin and coarse-kernel mixed well-posedness, equal-order
     $k = 2$ $C^1$-spline spurious-mode analysis, and 2D/3D Hagen–Poiseuille analytical benchmarks
     including the stenotic carotid flux check $\approx 199.1\,\mathrm{mm}^3/\mathrm{s}$
     (Sections 5.2.1 and 5.2.2).
- **External numerical experiments outside formal scope**: Numerical finite-cell solver plots
  generated in Python/Nutils on $32 \times 32$, $35 \times 35$, and $70 \times 70$ rasterized PNG
  images and the ITK-SNAP preprocessing / Nutils simulation on the external $85 \times 70 \times 80$
  patient-specific carotid CT-scan DICOM dataset are empirical software runs rather than
  mathematical theorems; their underlying discrete operators, stability conditions, anomaly
  phenomena, and analytical Poiseuille/elasticity reference comparisons are formalized directly.

Two statement discrepancies in `arXiv:2106.12347v1` (the 3D region Euler-characteristic formula in
Eq. (19) and the omitted Nitsche boundary pressure traction term in Eq. (46b)) are documented with
Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations live inside `namespace Papers.arxiv_2106_12347` (with section
sub-namespaces `.ImageSegmentation`, `.VoxelTopology`, `.ImmersedFiniteCell`,
`.LinearElasticity`, and `.StabilizedStokes`).

| Paper Section (`arXiv:2106.12347v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1 B-spline level set construction & §3.2 THB-spline refinement (`image_segmentation.tex` Eqs. (1)–(6); `adaptive_segmentation.tex` Eqs. (27)–(31)) | `Papers/arxiv_2106_12347/SplineSegmentation.lean` | `ImageSegmentation.voxelTransform`, `voxelMesh`, `voxelGrayscale`, `thbConvolutionKernel`, `bsplineConvolutionKernel`, `regularLevelSet_eq_bsplineSum`, `integral_quasiInterp_voxelGrayscale_eq`, `windowAnomalyVoxels`, `nestedVoxelRefinementDomains`, `activeVoxelMesh`, `activeLevelSplineSet`, `thbBasisIndexSet`, `quasiInterp_eq_sum_thbBasisIndexSet`, `exists_thb_voxel_segmentation_2d_witness` |
| §2.2 Occurrence of topological anomalies (`image_segmentation.tex` Eqs. (6)–(16), Fig. 4) | `Papers/arxiv_2106_12347/FourierFiltering.lean` | `ImageSegmentation.gaussianKernel`, `fourier_gaussianKernel`, `bsplineSmoothingWidth`, `probVar_twoPassBSplineKernel`, `fourier_boxcarFeature_convolution_gaussianKernel`, `tendsto_ortizCosSum_eq_sinc`, `tendsto_ortizLevelSet_eq_convolution`, `approxLevelSetFirstTerm_eq_ortizLevelSet_one`, `figure4_mesh_halving_restoration` |
| §3.1 Moving-window topological anomaly detection (`adaptive_segmentation.tex` Eqs. (17)–(26)) | `Papers/arxiv_2106_12347/WindowTopology.lean` | `VoxelTopology.toCubicalComplex`, `connectedRegions`, `voxelEulerChar_eq_sum_connectedRegions`, `eulerChar_eq_bettiNumber_two`, `eulerChar_eq_bettiNumber_three`, `hollowShell3D_eulerChar_ne_one_sub`, `movingWindow`, `windowCompare_compl`, `boundaryMask_compl`, `filterMask_compl` |
| §3.1.2–3.1.3 & §3.3 Window comparison & masking examples (`comparison.tex` Fig. 7; `adaptive_segmentation.tex` Figs. 8–10) | `Papers/arxiv_2106_12347/WindowBenchmarks.lean` | `VoxelTopology.voxelEulerChar_toFinset_eq_listEulerChar2`, `windowCompare_benchV1_benchS1`, `windowCompare_benchV1_benchS2`, `windowCompare_benchV3_benchS3`, `windowCompare_benchV3_filterMask_r2`, `windowCompare_benchV3_filterMask_r1`, `windowCompare_benchV3_filterMask_r3` |
| §4 The isogeometric finite cell method (`immersogeometric_formulation.tex` Eqs. (32)–(40), octree integration) | `Papers/arxiv_2106_12347/ImmersedFiniteCell.lean` | `ImmersedFiniteCell.backgroundMesh`, `interiorTrimmedMesh`, `boundaryTrimmedMesh`, `ghostFacetPairs`, `skeletonFacetPairs`, `existsUnique_immersedStokesStabilizedMixed`, `thbAmbientSpan`, `thbRestrictedSubmodule`, `exists_coordPolySubmodule_eqOn_meshElement_of_mem_thbAmbientSpan`, `immersedStrang_cutCellQuadrature`, `sum_volume_octreeSubbox_eq`, `octreeQuadOrder`, `octreeGaussLegendreRule`, `immersedGalerkin_octreeQuadrature_error_bound`, `immersedFiniteCell_2d_witness` |
| §5.1 Uniaxial extension linear elasticity (`linearelasticity.tex` Eqs. (41)–(43), Figs. 12–13) | `Papers/arxiv_2106_12347/LinearElasticity.lean` | `LinearElasticity.IsStrongLinearElasticityOn`, `effectiveElasticModulus`, `elasticity_variational_consistency`, `isBoundedLipschitzDomain_unitSquare`, `elasticityGalerkin_conforming_wellPosed`, `elasticityGalerkin_lifted_conforming_eq`, `elasticityGalerkin_unitSquare_wellPosed`, `dualStrutIntact_benchmark`, `dualStrutAnomaly_benchmark` |
| §5.2 Discrete stabilized Stokes operators (`2Dstokes.tex` Eq. (45)–(46)) | `Papers/arxiv_2106_12347/StokesStabilization.lean` | `StabilizedStokes.stokesNitschePrimalForm`, `stokesGhostPenaltyForm`, `stokesSkeletonPenaltyForm`, `isCoercive_stokesNitscheGhostForm`, `existsUnique_stokesStabilizedMixed`, `existsUnique_stokesStabilizedMixed_of_disjoint_ker`, `spline2Cell_unstabilized_singular`, `spline2Cell_stabilized_existsUnique` |
| §5.2.1–5.2.2 Continuum carotid Stokes & Poiseuille benchmarks (`2Dstokes.tex` Eq. (44), `3Dstokes.tex`) | `Papers/arxiv_2106_12347/StabilizedStokes.lean` | `StabilizedStokes.IsStrongCarotidStokesOn`, `stokesOutflowFlux_twoBranch_eq_neg_inflowFlux`, `stokesNitscheCont_consistent`, `not_stokesPaperCont_consistent_unitSquare`, `stokesNitscheCont_pureDirichlet_singular_component`, `poiseuille2D_strongStokes`, `hagenPoiseuille3D_strongStokes`, `hagenPoiseuille3D_flux`, `hagenPoiseuille3D_stenotic_flux_bounds` |

In addition, general multi-level Giannelli–Jüttler–Speleers truncated hierarchical B-splines and
mass-preserving quasi-interpolation are developed in
`PaperLib/NumericalAnalysis/Approximation/TruncatedHierarchical/Basic.lean` and
`PaperLib/NumericalAnalysis/Approximation/TruncatedHierarchical/QuasiInterp.lean`.

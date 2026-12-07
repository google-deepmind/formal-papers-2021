# Formalization of `arXiv:2111.13742v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Lemma 1 (`poisson.tex:384`), the prose states that the smallest angle is "greater than
  $\arcsin(r / (2R))$" followed immediately by the displayed non-strict inequality
  $\sin(\alpha) \ge r / (2R)$; the exact relation for the smallest angle is equality
  (`triangleMinAngle_eq_arcsin`), while every interior angle satisfies the non-strict lower bound
  (`angle_ge_arcsin_shortestEdge_div_two_mul_circumradius`).
- In Lemma 3 (`poisson.tex:435–437`), the polygonal boundary spacing condition is formulated for
  consecutive sample points along each polygon edge (`BoundaryConsecutiveSpacing`), and triangles
  belonging to the triangulation of $\Omega$ are characterized by having their open interior
  contained in $\Omega$ (`circumcenter_mem_closure_of_polygonal_region`), which holds automatically
  for every Delaunay triangle of $X \subseteq \overline{\Omega}$ when $\Omega$ is convex
  (`circumcenter_mem_closure_of_convex_polygon`).
- Compiled-source statement discrepancies in `arXiv:2111.13742v1` and their formal counterexamples
  and amended versions are documented below.

All references below are to the compiled LaTeX source `poisson.tex` of `arXiv:2111.13742v1`.

### 1. Higher-dimensional case (`d > 2`) of Lemma 2 (`poisson.tex:393–420`)

- **Source statement**: For $d > 2$, Lemma 2 states that if $\Delta$ is an arbitrary two-dimensional
  face of a cell of the Delaunay triangulation of $X$ and the circumcenter of $\Delta$ itself lies
  in $\Omega$, then every angle $\alpha$ of $\Delta$ satisfies
  $\sin(\alpha) \ge \frac{1 - L - \varepsilon L}{2 + 2\varepsilon}$.
- **Note**: The proof (`poisson.tex:409`) invokes the Delaunay empty-circle property to
  conclude that no sample point $\mathbf{v} \in X$ lies in the interior of $\Delta$'s circumcircle.
  While valid for $d = 2$, for $d > 2$ a cell of the Delaunay triangulation only has an empty
  $d$-dimensional circumsphere; the equatorial circumsphere of a two-dimensional triangular face
  $\Delta$ need not be empty of other points of $X$.
- **Formal counterexample**: `Papers.arxiv_2111_13742.lemma2_dim3_counterexample` in
  [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean) constructs a compact convex box
  $\Omega = [-12.1, 12.1]^2 \times [0, 2] \subset \mathbb{R}^3$, constant radius $\rho \equiv 1$
  ($L = 0$), $\varepsilon = 2 > 0$, a finite strictly empty-disk and maximally covering sample set
  $X \subset \Omega$, and a three-dimensional Delaunay tetrahedron $T$ whose two-dimensional face
  $\Delta$ has circumcenter $(0, 0, 1/10) \in \operatorname{int}(\Omega)$ while one of its interior
  angles satisfies $\sin(\alpha) < \frac{21}{202} < \frac{1}{6} = \frac{1 - L - \varepsilon L}{2 + 2\varepsilon}$.
- **Amended statements**:
  - For $d = 2$ (or any triangle whose own open circumsphere is empty of $X$):
    `sin_angle_ge_of_delaunayTriangle` and `angle_ge_arcsin_of_delaunayTriangle` in
    [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean).
  - For arbitrary $d \ge 2$, assuming instead that the circumcenter of the enclosing $d$-simplex
    lies in $\Omega$ (matching the subsequent remark at `poisson.tex:422–425`):
    `sin_face_angle_ge_of_delaunaySimplex` and `face_angle_ge_arcsin_of_delaunaySimplex` in
    [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean).

### 2. Parameter condition `L * ε < 1` vs. `(1 + ε) * L < 1` in Lemma 2 (`poisson.tex:394, 414–417`)

- **Source statement**: Lemma 2 assumes $L\varepsilon < 1$ (with $\varepsilon \ge 0$ in line 394
  and $\varepsilon > 0$ in line 396), and the proof rearranges
  $|\mathbf{z} - \mathbf{x}| \le (1 + \varepsilon)(\rho(\mathbf{x}) + L|\mathbf{z} - \mathbf{x}|)$
  to obtain $|\mathbf{z} - \mathbf{x}| \le \rho(\mathbf{x})\frac{1 + \varepsilon}{1 - L - \varepsilon L}$
  (`poisson.tex:416`) before applying $\arcsin\left(\frac{1 - L - \varepsilon L}{2 + 2\varepsilon}\right)$.
- **Note**: Dividing by $1 - L - \varepsilon L$ requires $(1 + \varepsilon)L < 1$, which is
  strictly stronger than $L\varepsilon < 1$ whenever $L \ge 1$. Under $L\varepsilon < 1$ and
  $\varepsilon > 0$ alone, the right-hand side of line 416 can be strictly negative while the
  circumradius is positive, and the argument $\frac{1 - L - \varepsilon L}{2 + 2\varepsilon}$ of
  $\arcsin$ can fall below $-1$.
- **Formal counterexample**: `Papers.arxiv_2111_13742.lemma2_circumradius_bound_counterexample`
  in [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean) exhibits a concrete two-dimensional variable
  maximal Poisson-disk sampling on the open convex unit square $(0, 1)^2$ with finite corner set
  $X$, `rho2D` radius function having sharply attained Lipschitz constant $L = 4$, and
  $\varepsilon = 1/10 > 0$ (so $L\varepsilon = 2/5 < 1$), together with a Delaunay triangle $t$
  whose circumcenter lies in $(0, 1)^2$, for which
  $\rho(t_i)\frac{1 + \varepsilon}{1 - L - \varepsilon L} < 0 < R_t$ at every vertex and
  $\frac{1 - L - \varepsilon L}{2 + 2\varepsilon} = -\frac{17}{11} < -1$.
- **Amended statements**: `circumradius_le_of_isDelaunaySimplex` and all five `arcsin` angle-bound
  theorems (`angle_ge_arcsin_of_delaunayTriangle`, `triangleMinAngle_ge_arcsin_of_delaunayTriangle`,
  `face_angle_ge_arcsin_of_delaunaySimplex` in [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean), and
  `angle_ge_arcsin_of_polygonal_delaunayTriangle`,
  `angle_ge_arcsin_of_convex_polygon_delaunayTriangle` in
  [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean)) explicitly assume $(1 + \varepsilon)L < 1$ with
  $\varepsilon \ge 0$ (keeping the argument of $\arcsin$ in $(0, 1/2] \subseteq [-1, 1]$), while the
  corresponding sine lower bounds hold for all $\varepsilon \ge 0$ and $L \ge 0$.

### 3. Discontinuities in the 3D piecewise-linear radius formula (Equation (6), `poisson.tex:679–691`)

- **Source statement**: Equation (6) defines the middle branch as
  $A(D(\mathbf{x}) - F r_{2D}(\mathbf{x}_p)) + \frac{H}{2}$ for
  $F\rho_{2D}(\mathbf{x}_p) \le D(\mathbf{x}) \le \frac{\rho_{\max} - r_2(\mathbf{x}_p)}{A}$
  (using four notations $\rho_2, r_2, \rho_{2D}, r_{2D}$ for the 2D fracture radius at
  $\mathbf{x}_p$), while the surrounding text describes a continuous piecewise-linear function
  constant up to $F\rho_2(\mathbf{x}_p)$ and increasing with slope $A$ up to $\rho_{\max}$.
- **Note**: The constant term $+\frac{H}{2}$ causes a jump discontinuity at
  $D(\mathbf{x}) = F\rho_2(\mathbf{x}_p)$ whenever $\rho_2(\mathbf{x}_p) > H/2$, and omitting
  $+ F\rho_2(\mathbf{x}_p)$ in the upper cutoff causes a second mismatch at
  $D(\mathbf{x}) = (\rho_{\max} - \rho_2(\mathbf{x}_p))/A$ whenever $F, A, \rho_2(\mathbf{x}_p) > 0$.
- **Formal counterexamples**: `Papers.arxiv_2111_13742.rho3D_literal_discontinuous_example` and
  `Papers.arxiv_2111_13742.rho3D_literal_upper_cutoff_jump` in
  [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean).
- **Formalized statement**: `rho3DRadius ρ₂ ρMax A F d := min ρMax (ρ₂ + A * max 0 (d - F * ρ₂))`
  in [Defs.lean](Papers/arxiv_2111_13742/Defs.lean), with exact branch identities, range bounds, and $A$-Lipschitz
  continuity proved in [SamplingAlgorithm.lean](Papers/arxiv_2111_13742/SamplingAlgorithm.lean).

### 4. Numerical evaluation of the theoretical minimum angle at `A = 0.1` (`poisson.tex:918, 922, 1095`)

- **Source statement**: Sections 4.1 and 4.3 state that for a maximal Poisson-disk sampling
  ($\varepsilon = 0$) with Lipschitz constant $A = 0.1$, the theoretical minimum angle is
  $27.04^\circ$ (and the largest possible maximum angle is $125.92^\circ$).
- **Note**: Substituting $L = 0.1$ and $\varepsilon = 0$ into Lemma 2 gives
  $\arcsin\left(\frac{1 - 0.1}{2}\right) = \arcsin(0.45) \approx 26.74^\circ$ (corresponding to a
  maximum angle of $\approx 126.51^\circ$), strictly less than $27^\circ < 27.04^\circ$. The
  quoted value $27.04^\circ$ corresponds instead to $\arcsin\left(\frac{1}{2(1 + 0.1)}\right)$.
- **Formal verification**: `Papers.arxiv_2111_13742.section4_angle_bound_numerical_check` in
  [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean).

## Source & Attribution

- **Title**: *Variable resolution Poisson-disk sampling for meshing discrete fracture networks*
- **Author(s)**: Johannes Krotz, Matthew R. Sweeney, Jeffrey D. Hyman, Juan M. Restrepo, Carl W. Gable
- **Copyright**: Copyright © 2021 Johannes Krotz, Matthew R. Sweeney, Jeffrey D. Hyman, Juan M. Restrepo, Carl W. Gable (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13742 (`arXiv:2111.13742v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, remarks, radius-function
properties, background-grid cell-list soundness results, and deterministic algorithmic invariants
and termination properties from Sections 2.2 and 3 of `arXiv:2111.13742v1` (`poisson.tex`),
together with counterexamples for four statement discrepancies documented in
`## Formalization Notes` and concrete intended-domain non-vacuity witnesses.

Empirical benchmarks, timing plots, histograms, and software workflows in Sections 3.1 and 4
(`dfnWorks`, runtime scaling fits, and 2D/3D mesh visualizations) are outside the scope of formal
theorem proving; the theoretical angle bound quoted in Sections 4.1 and 4.3 is checked explicitly.

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with no `sorry`s and no additional axioms, isolated inside
`namespace Papers.arxiv_2111_13742`.

## Section-to-Module Mapping

| Source section / item (`poisson.tex`) | Module | Main declarations |
|:--- |:--- |:--- |
| Sec. 2.2, Equation (4), Sec. 3.4 | [Defs.lean](Papers/arxiv_2111_13742/Defs.lean) | `inhibitionRadius`, `IsEmptyDisk`, `IsStrictEmptyDisk`, `IsMaximalCovering`, `IsVariableMaximalPDS`, `IsDelaunaySimplex`, `triangleShortestEdge`, `triangleMinAngle`, `BoundaryConsecutiveSpacing`, `rho2D`, `rho3DRadius`, `annulusInnerRadius`, `annulusOuterRadius`, `neighborCellsPlus`, `exclusionCellsMinus`, `occupiedCells` |
| Sec. 2.2, Lemma 1 (Equation (1)) | [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean) | `sin_angle_eq_dist_div_two_mul_circumradius`, `sin_angle_ge_shortestEdge_div_two_mul_circumradius`, `angle_ge_arcsin_shortestEdge_div_two_mul_circumradius`, `sin_triangleMinAngle_eq`, `triangleMinAngle_eq_arcsin` |
| Sec. 2.2, Lemma 2 & Remark 1 | [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean) | `face_circumradius_le`, `circumradius_le_of_isDelaunaySimplex`, `sin_angle_ge_of_delaunayTriangle`, `angle_ge_arcsin_of_delaunayTriangle`, `sin_face_angle_ge_of_delaunaySimplex`, `face_angle_ge_arcsin_of_delaunaySimplex` |
| Sec. 2.2, Remark 3 (Equation (3)) | [AngleBounds.lean](Papers/arxiv_2111_13742/AngleBounds.lean) | `circumradius_outside_algebra`, `circumradius_outside_hyperplane_bound`, `sin_face_angle_ge_of_outside_hyperplane`, `face_angle_ge_arcsin_of_outside_hyperplane` |
| Sec. 2.2, Lemma 3 (Equation (2)) | [CircumcenterInside.lean](Papers/arxiv_2111_13742/CircumcenterInside.lean) | `mem_closedBall_midpoint_of_cap`, `min_dist_endpoints_le_div_sqrt_two`, `mem_pair_of_mem_diameter_ball`, `finite_inter_compact_of_isEmptyDisk`, `circumcenter_mem_closure_of_polygonal_region`, `circumcenter_mem_closure_of_convex_polygon`, `boundaryConsecutiveSpacing_of_constant_coverage` |
| Sec. 3.2–3.4 (Equations (5)–(6), Figures 2–3, Alg. 1) | [SamplingAlgorithm.lean](Papers/arxiv_2111_13742/SamplingAlgorithm.lean) | `rho2D_eq_clamp`, `lipschitzWith_rho2D`, `rho3DRadius_bounds`, `lipschitzWith_rho3DRadius`, `annulusInnerRadius_le_dist_of_emptyDisk`, `dist_le_annulusOuterRadius_of_balls_meet`, `mem_annulus_of_maximal_covering`, `subsingleton_inter_cell_of_diam_lt`, `inhibitionRadius_lt_dist_of_notMem_neighborCellsPlus`, `dist_le_inhibitionRadius_of_mem_exclusionCellsMinus`, `exists_conflict_of_mem_occupiedCells`, `GridAccepts`, `gridAccepts_iff_forall_emptyDisk`, `isEmptyDisk_insert_of_gridAccepts`, `occupiedCells_insert`, `card_le_of_isEmptyDisk_totallyBounded` |
| Combined 2D/3D corollaries, formalization notes disproofs & non-vacuity witnesses | [Counterexamples.lean](Papers/arxiv_2111_13742/Counterexamples.lean) | `sin_angle_ge_of_polygonal_delaunayTriangle`, `sin_angle_ge_of_convex_polygon_delaunayTriangle`, `circumradius_outside_of_boundary_clearance`, `lemma2_dim3_counterexample`, `lemma2_circumradius_bound_counterexample`, `rho3D_literal_discontinuous_example`, `section4_angle_bound_numerical_check`, `intended_domain_2d_witness`, `intended_domain_3d_outside_witness` |

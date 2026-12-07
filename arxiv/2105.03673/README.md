# Generalization of Apollonius Circle (`arXiv:2105.03673v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper **Generalization of Apollonius Circle** by Ömer Avcı,
Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan (`arXiv:2105.03673v1`).

## Source & Attribution

- **Title**: *Generalization of Apollonius Circle*
- **Author(s)**: Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, Halil Salih Orhan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.03673 (`arXiv:2105.03673v1`, submitted 2021-05-08); arXiv math.MG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every compiled definition, theorem, and corollary in `Apollonius.tex`
(`arXiv:2105.03673v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.

All paper-specific declarations reside under `namespace Papers.arxiv_2105_03673` and operate on
canonical Euclidean affine torsors (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
[NormedAddTorsor V P]`, specialized to Euclidean planes `[Fact (Module.finrank ℝ V = 2)]` and
`EuclideanSpace ℝ (Fin 2)` for two-dimensional line, circle-intersection, and witness results),
reusing `EuclideanGeometry.Sphere`, `Sphere.apollonius`, `Sphere.power`, `Sphere.IsTangentAt`,
`Sphere.IsDiameter`, `Affine.Triangle`, `Affine.Simplex.Scalene`, `Affine.Triangle.circumcenter`,
`Affine.Triangle.circumsphere`, `Affine.Triangle.sideline`, `Affine.Triangle.angleBisectorLine`,
`EuclideanGeometry.angleBisectorPoint`, `AffineSubspace.perpBisector`,
`EuclideanGeometry.inversion`, `EuclideanGeometry.baryPoint`, `EuclideanGeometry.baryDet3`, and
`EuclideanGeometry.Sphere.radicalAxis`.

Where statements in `arXiv:2105.03673v1` omit non-degeneracy hypotheses used in the authors'
proofs, the repaired theorems state the exact sharp conditions and are accompanied by compiling
counterexamples in `EuclideanSpace ℝ (Fin 2)` documented under `## Formalization Notes` below.

## Section-to-Module Mapping

| Source Section (`Apollonius.tex`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| **Section 1: Preliminaries — Classical Apollonius, $K_A(B, C)$, Radical Axis** (lines 203–264) | `Papers/arxiv_2105_03673/Preliminaries.lean` | Classical Apollonius locus (`apollonius_locus_eq_sphere`, `apollonius_locus_eq_perpBisector`, `apollonius_perpBisector_planar_line`), vertex-referenced Apollonius circle $K_A(B, C)$ (`apolloniusCirclePt`, `apolloniusCirclePt_locus_div_eq`, `apolloniusCirclePt_locus_mul_eq`), and radical axis characterization (`radicalAxis_locus_and_orthogonal`, `radicalAxis_locus_and_orthogonal_planar`). |
| **Section 1: Preliminaries — Angle Bisectors & Circumcenter Tangency** (lines 265–283) | `Papers/arxiv_2105_03673/TriangleApollonius.lean` | Internal and external angle-bisector intersections and diameter property (`externalAngleBisector`, `internalAngleBisector_inter_side`, `externalAngleBisector_inter_side`, `angleBisectors_inter_side_mem_apolloniusCirclePt`) and circumradius tangency $AO \perp A M_A(B, C)$ (`circumcenter_line_isTangentAt_apolloniusCirclePt`) on `T : Affine.Triangle ℝ P` with `T.Scalene`. |
| **Section 1: Preliminaries — Lemoine Line & Isodynamic Points** (lines 285–292) | `Papers/arxiv_2105_03673/IsodynamicPoints.lean` | Lemoine line collinearity (`collinear_apolloniusCenterPt_lemoine`), center distinctness (`apolloniusCenterPt_ne_rot`), existence of the two isodynamic points $S_1 \ne S_2$ collinear with the circumcenter $O$ (`exists_isodynamic_points_and_collinear_circumcenter`), and $3$-$4$-$5$ right scalene witness (`exists_scalene_apollonius_preliminaries_witness`). |
| **Section 2: Results — Power-Ratio Loci & Intersecting Circles** (lines 294–345) | `Papers/arxiv_2105_03673/PowerRatioLocus.lean` | Generalized Apollonius power-ratio locus $P_{\Gamma_1}(X) = k P_{\Gamma_2}(X)$ (`powerRatioLocus`, `mem_powerRatioLocus_iff_dist_sq`, `powerRatioCenter_vsub_left_eq_smul`, `generalized_apollonius_circle_dichotomy`), positive-radius circle locus for two-point intersecting circles (`powerRatioLocus_eq_circle_of_inter_two`, `powerRatioLocus_eq_circle_of_dist_center_lt`), and externally tangent singleton counterexample (`exists_tangent_circles_powerRatioLocus_singleton`). |
| **Section 2: Results — Non-Intersecting Circles Classification** (lines 346–374) | `Papers/arxiv_2105_03673/NonIntersectingLocus.lean` | Sharp four-branch locus classification via `powerRatioDiscriminant`, `powerRatioRootPos`, and `powerRatioRootNeg` when circles do not meet in two distinct points (`not_inter_two_iff_dist_center`, `powerRatioDiscriminant_nonneg_of_not_inter_two`, `powerRatioLocus_classification_of_not_inter_two`, `powerRatioLocus_classification_of_center_eq`), plus boundary witnesses (`exists_disjoint_circles_one_gt_powerRatioRootPos`, `exists_concentric_circles_one_eq_powerRatioRootPos_empty`). |
| **Section 2: Results — Generalized Apollonius Circle $K_A(\Gamma_1, \Gamma_2)$** (lines 376–395) | `Papers/arxiv_2105_03673/GeneralizedApolloniusCircle.lean` | Generalized Apollonius circle $K_A(\Gamma_1, \Gamma_2)$ and pencil power identity (`genApolloniusCircle`, `power_genApolloniusCircle`), common-point incidence (`mem_genApolloniusLocus_of_mem_of_mem`, `mem_genApolloniusCircle_of_mem_of_mem`), circumcircle equivalence for $\triangle S_1 A S_2$ (`genApolloniusCircle_eq_circumsphere`), and planar witness (`exists_intersecting_circles_genApolloniusCircle_eq_circumsphere`). |
| **Section 2: Results — Generalized Lemoine Criterion** (lines 396–434) | `Papers/arxiv_2105_03673/GeneralizedLemoine.lean` | Zero-radius point-sphere specialization recovering $K_A(B, C)$ (`genApolloniusCircle_point_spheres`), cyclic polynomial identity `power_prod_sub_eq_genLemoine`, generalized Lemoine collinearity equivalences (`collinear_genApolloniusCenters_iff`, `collinear_genApolloniusCenters_iff_power_prod`, `collinear_genApolloniusCenters_iff_power_ratio_prod`), and equilateral-center / equal-radius corollaries (`collinear_genApolloniusCenters_of_equilateral_or_radii_eq`, `collinear_genApolloniusCenters_of_isScalene_of_radii_eq`). |
| **Section 2: Results — Coinciding Radical Axes** (lines 447–488) | `Papers/arxiv_2105_03673/RadicalAxesCoincidence.lean` | Circumcenter power formula (`power_genApolloniusCircle_circumcenter`), equal-power and coinciding radical axes passing through the circumcenter $O$ (`circumcenter_mem_radicalAxes_of_collinear`, `genApolloniusCenter_eq_rot_iff`, `radicalAxes_eq_and_circumcenter_mem_of_collinear`, `radicalAxes_eq_and_circumcenter_mem_planar`, `radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero`). |
| **Section 2: Results — Boundary Counterexamples & Witness** (lines 396–488) | `Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean` | Planar counterexamples (`exists_collinear_centers_genLemoine_ne`, `exists_equilateral_equal_radii_not_collinear_junk`, `exists_coinciding_genApolloniusCircles_radicalAxis_ne`) and a generic scalene unequal-radii planar witness (`exists_nonEquilateral_unequalRadii_genLemoine_witness`). |
| **Umbrella Export** | `Papers/arxiv_2105_03673.lean` | Re-exports all nine submodules of `Papers.arxiv_2105_03673`. |

## Formalization Notes

The notes below document geometric non-degeneracy conditions that are implicitly assumed in the
proofs of `Apollonius.tex` (`arXiv:2105.03673v1`), together with
their compiling planar counterexamples and repaired Lean 4 theorems in
`namespace Papers.arxiv_2105_03673`.

### 1. Two-Point Intersection Requirement for Power-Ratio Circles

- **Source location**: Section 2 (`\section{Results }`), second theorem ("Possible values of the
  power ratio", `Apollonius.tex:333-344`, `arXiv:2105.03673v1`).
- **Note**: The theorem states that if $\Gamma_1, \Gamma_2$ are two intersecting circles in the
  plane, then the locus $P_{\Gamma_1}(X) = k P_{\Gamma_2}(X)$ is a circle for every
  $k \in \mathbb{R} \setminus \{1\}$. In the proof (`Apollonius.tex:341-343`), the authors denote
  the intersection points by $A, B$ and conclude that there are at least two points satisfying
  Equation (2.2), so the locus cannot be a single point or empty. When $\Gamma_1$ and $\Gamma_2$
  are tangent (meeting at a single point $A = B$), this step does not apply, and at a critical
  ratio the locus collapses to the tangency point rather than a positive-radius circle.
- **Counterexample in Lean**: `Papers.arxiv_2105_03673.exists_tangent_circles_powerRatioLocus_singleton`
  (`Papers/arxiv_2105_03673/PowerRatioLocus.lean`) constructs externally tangent circles
  $\Gamma_1 = \langle (0, 0), 1 \rangle$ and $\Gamma_2 = \langle (2, 0), 1 \rangle$ in
  `EuclideanSpace ℝ (Fin 2)` (meeting at $(1, 0)$) and verifies that for $k = -1 \ne 1$,
  `powerRatioLocus Γ₁ Γ₂ (-1) = {(1, 0)}`, which equals no positive-radius circle.
- **Repaired statement**: `Papers.arxiv_2105_03673.powerRatioLocus_eq_circle_of_inter_two` (and
  the planar center-distance version `powerRatioLocus_eq_circle_of_dist_center_lt`) assumes two
  distinct common points $A \ne B$ on $\Gamma_1$ and $\Gamma_2$.

### 2. Exclusion of $k = 1$ and Concentric Circles in the Non-Intersecting Classification

- **Source location**: Section 2 (`\section{Results }`), third theorem ("Possible values of the
  power ratio", `Apollonius.tex:346-360`, `arXiv:2105.03673v1`).
- **Note**: For two circles $\Gamma_1, \Gamma_2$ not intersecting at two distinct points, branch
  (i) states that the locus $P_{\Gamma_1}(X) = k P_{\Gamma_2}(X)$ is a line when $k = 1$, branch
  (ii) a single point when $k = k_\pm$, and branch (iii) a circle when $k > k_+$ or $k < k_-$. Two
  boundary cases overlap:
  1. For non-concentric circles, $(1 - k_+)(1 - k_-) = |O_1 O_2|^2 / r_2^2 > 0$, so $k = 1$ always
     satisfies either $k > k_+$ or $k < k_-$ (for instance when $r_1 = r_2 < \frac{1}{2}|O_1 O_2|$),
     making branch (iii) overlap with branch (i) unless $k \ne 1$ is explicitly required in (iii).
  2. For concentric circles ($O_1 = O_2$) with distinct positive radii $r_1 \ne r_2$, $|O_1 O_2| = 0$
     gives $1 \in \{k_+, k_-\}$, while $P_{\Gamma_1}(X) - P_{\Gamma_2}(X) = r_2^2 - r_1^2 \ne 0$
     everywhere, so at $k = 1$ the locus is empty rather than a line or a single point.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2105_03673.exists_disjoint_circles_one_gt_powerRatioRootPos`
    (`Papers/arxiv_2105_03673/NonIntersectingLocus.lean`): for $\Gamma_1 = \langle (0, 0), 1 \rangle$
    and $\Gamma_2 = \langle (4, 0), 1 \rangle$, $k_+ = -7 + 4\sqrt{3} < 1$, yet at $k = 1$ the locus
    is the unbounded radical-axis line $x = 2$ and equals no sphere.
  - `Papers.arxiv_2105_03673.exists_concentric_circles_one_eq_powerRatioRootPos_empty`
    (`Papers/arxiv_2105_03673/NonIntersectingLocus.lean`): for concentric circles
    $\Gamma_1 = \langle (0, 0), 1 \rangle$ and $\Gamma_2 = \langle (0, 0), 2 \rangle$, $k_+ = 1$,
    yet `powerRatioLocus Γ₁ Γ₂ 1 = ∅`.
- **Repaired statement**: `Papers.arxiv_2105_03673.powerRatioLocus_classification_of_not_inter_two`
  assumes $r_1 > 0$, $r_2 > 0$, and $O_1 \ne O_2$, proves $k_\pm \ne 1$, and includes $k \ne 1$ in
  branch (iii), while `Papers.arxiv_2105_03673.powerRatioLocus_classification_of_center_eq`
  (building on `powerRatioLocus_one_eq_empty_of_center_eq`) covers concentric distinct circles for
  every $k \in \mathbb{R}$. (Also note that `Apollonius.tex:368,370` reverses the inequality sign in the
  $|O_1 O_2| \ge r_1 + r_2$ case, though the resulting discriminant nonnegativity on line 372 holds
  unconditionally.)

### 3. Non-Collinear Centers and Non-Equal Cross-Powers in the Generalized Lemoine Criterion

- **Source location**: Section 2 (`\section{Results }`), Theorem 2.4 (``, Equation
  ``, `Apollonius.tex:396-423`, `arXiv:2105.03673v1`).
- **Note**: Theorem 2.4 states for arbitrary planar circles $\Gamma_1, \Gamma_2, \Gamma_3$ that the
  centers $M_{O_1}(\Gamma_2, \Gamma_3)$, $M_{O_2}(\Gamma_3, \Gamma_1)$, and
  $M_{O_3}(\Gamma_1, \Gamma_2)$ are collinear if and only if Equation (2.5) holds. Its proof
  applies Menelaus's theorem to $\triangle O_1 O_2 O_3$ and divides by
  $P_{\Gamma_{i+1}}(O_i) - P_{\Gamma_{i+2}}(O_i)$:
  1. If $O_1, O_2, O_3$ are collinear, every point $M_i \in O_{i+1} O_{i+2}$ lies on that same line,
     so $M_1, M_2, M_3$ are automatically collinear even when Equation (2.5) fails.
  2. If $P_{\Gamma_{i+1}}(O_i) = P_{\Gamma_{i+2}}(O_i)$ (for example when $\triangle O_1 O_2 O_3$ is
     equilateral and $r_1 = r_2 = r_3$, which satisfies both hypotheses of Corollary 2.3), the power
     ratio equals $1$ and $K_{O_i}(\Gamma_{i+1}, \Gamma_{i+2})$ degenerates to the radical-axis line
     rather than a circle with a finite center $M_i$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2105_03673.exists_collinear_centers_genLemoine_ne`
    (`Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean`): $\Gamma_1 = \langle (0, 0), 2 \rangle$,
    $\Gamma_2 = \langle (1, 0), 3 \rangle$, and $\Gamma_3 = \langle (3, 0), 5 \rangle$ have positive
    radii, pairwise distinct centers, all six cross-powers nonzero and pairwise distinct at each
    center, positive generalized Apollonius radii, and collinear centers $M_1, M_2, M_3$ on the
    $x$-axis, while `genLemoineLHS Γ₁ Γ₂ Γ₃ ≠ genLemoineRHS Γ₁ Γ₂ Γ₃`.
  - `Papers.arxiv_2105_03673.exists_equilateral_equal_radii_not_collinear_junk`
    (`Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean`): unit circles at the equilateral
    vertices $(0, 0)$, $(2, 0)$, $(1, \sqrt{3})$ satisfy `genLemoineLHS = genLemoineRHS = 0`, while
    each locus `genApolloniusLocus` is a perpendicular bisector rather than a circle (and
    division-by-zero totalization sends $M_1, M_2, M_3$ to the non-collinear vertices $O_2, O_3, O_1$).
- **Repaired statement**: `Papers.arxiv_2105_03673.collinear_genApolloniusCenters_iff` (and
  Corollary 2.3 specializations `collinear_genApolloniusCenters_of_equilateral_or_radii_eq`,
  `collinear_genApolloniusCenters_of_equilateral_of_radii_sq_ne`, and
  `collinear_genApolloniusCenters_of_isScalene_of_radii_eq`) makes
  `AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center]` and
  $P_{\Gamma_{i+1}}(O_i) \ne P_{\Gamma_{i+2}}(O_i)$ explicit.

### 4. Pairwise Distinct Generalized Apollonius Centers (and Intermediate Sign Note) in Theorem 2.5

- **Source location**: Section 2 (`\section{Results }`), final theorem (`Apollonius.tex:447-488`,
  `arXiv:2105.03673v1`).
- **Note**:
  1. Assuming $\triangle O_1 O_2 O_3$ has circumcenter $O$ and $M_1, M_2, M_3$ are collinear, the
     theorem states that the radical axes $l_1, l_2, l_3$ of the pairs $(K_2, K_3)$, $(K_3, K_1)$,
     and $(K_1, K_2)$ are the same line and pass through $O$. While $P_{K_1}(O) = P_{K_2}(O) =
     P_{K_3}(O)$ holds without requiring pairwise distinctness of $M_1, M_2, M_3$
     (`circumcenter_mem_radicalAxes_of_collinear`), if two centers
     $O_1, O_2$ both lie on $\Gamma_3$ ($P_{\Gamma_3}(O_1) = P_{\Gamma_3}(O_2) = 0$), then
     $K_1 = K_2 = \Gamma_3$ (`genApolloniusCenter_eq_rot_iff`), so $M_1 = M_2 = O_3$ makes
     $\{M_1, M_2, M_3\}$ automatically collinear, while the equal-power locus of $(K_1, K_2)$ is the
     entire plane $\top$ rather than the $1$-dimensional radical axis $l_1 = l_2$.
  2. *Proof calculation note* (`Apollonius.tex:475-483`): Subtracting
     $R_2^2 = \frac{k}{(k - 1)^2}|O_1 O_3|^2 + \frac{k r_3^2 - r_1^2}{k - 1}$ from
     $|O M_2|^2 = \frac{k}{(k - 1)^2}|O_1 O_3|^2 + r^2$ gives
     $P_{K_2}(O) = r^2 - \frac{k r_3^2 - r_1^2}{k - 1}$ (`power_genApolloniusCircle_circumcenter`),
     whereas `Apollonius.tex:481-483` writes $+$ instead of $-$; because the same sign is used for
     both $P_{K_2}(O)$ and $P_{K_3}(O)$ on line 485, the equivalence $P_{K_2}(O) = P_{K_3}(O) \iff
     \text{Eq. (2.5)}$ is unaffected.
- **Counterexample in Lean**: `Papers.arxiv_2105_03673.exists_coinciding_genApolloniusCircles_radicalAxis_ne`
  (`Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean`) constructs
  $\Gamma_1 = \langle (0, 0), 1 \rangle$, $\Gamma_2 = \langle (6, 0), 2 \rangle$, and
  $\Gamma_3 = \langle (3, 4), 5 \rangle$ in `EuclideanSpace ℝ (Fin 2)` ($6$-$5$-$5$ center triangle,
  positive radii, distinct cross-powers at each center, positive radii of $K_1, K_2, K_3$, and
  collinear $M_1, M_2, M_3$), where $K_1 = K_2 = \Gamma_3$ gives
  `K₁.radicalAxis K₂ = ⊤` while `K₂.radicalAxis K₃` is $1$-dimensional, so $l_1 \ne l_3$.
- **Repaired statement**: `Papers.arxiv_2105_03673.radicalAxes_eq_and_circumcenter_mem_of_collinear`
  and `radicalAxes_eq_and_circumcenter_mem_planar` require $M_1, M_2, M_3$ to be pairwise distinct
  (which holds automatically whenever no circle passes through another's center, proved in
  `genApolloniusCenters_pairwise_ne_of_powers_ne_zero` and
  `radicalAxes_eq_and_circumcenter_mem_of_powers_ne_zero`).

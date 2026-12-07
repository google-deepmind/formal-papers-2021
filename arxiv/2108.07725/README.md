# Bulging Triangles: Generalization of Reuleaux Triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Norihiro Someyama, *"Bulging Triangles: Generalization of Reuleaux Triangles"* (`arXiv:2108.07725v1`, *Global Journal of Advanced Research on Classical and Modern Geometries*, ISSN: 2284-5569, Vol. 10 (2021), Issue 2, pp. 166–177).

## Formalization Notes

### 1. Inequality Direction and Parameter Interval in Theorem 2.2 (``)

- **Source location**: `_arXiv__Bulging_Triangle.tex` (`arXiv:2108.07725v1`), Section 2.3, Theorem 2.2 (``, lines 494–608).
- **Note**:
  1. For a right-angled bulging triangle `\triangle_R BCA` with `\angle BCA = \pi/2`, leg lengths `a = \lvert\overline{BC}\rvert \le b = \lvert\overline{CA}\rvert`, and `\theta_0 := \pi b / (2(a + b))`, Theorem 2.2 states:
     - `\lvert\widetilde{AB}\rvert^2 \ge \lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2` if `\angle ABC \in [\pi/4, \theta_0]`,
     - `\lvert\widetilde{AB}\rvert^2 < \lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2` if `\angle ABC \in (\theta_0, \pi/2)`,
     with equality when `\angle ABC = \theta_0` or `a = b`.
  2. In the proof (lines 570–597), the author defines
     `F(t) := \frac{(\lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2) - \lvert\widetilde{AB}\rvert^2}{a^2 + b^2} = \frac{b^2 - a^2}{b^2} t^2 - \pi t + \frac{\pi^2}{4}`
     for `t = \arctan(b/a) = \angle ABC \in [\pi/4, \pi/2)`, and correctly proves `F(t) > 0` on `[\pi/4, \theta_0)`, `F(\theta_0) = 0`, and `F(t) < 0` on `(\theta_0, \pi/2)`. Because the numerator of `F(t)` is `(\lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2) - \lvert\widetilde{AB}\rvert^2`, `F(t) < 0` is equivalent to `\lvert\widetilde{AB}\rvert^2 > \lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2` (and `F(t) > 0` to `\lvert\widetilde{AB}\rvert^2 < \lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2`); the two inequality signs in the theorem statement are transposed relative to `F(t)`.
  3. Furthermore, for every `u = b/a > 1`, `\frac{\pi u}{2(1 + u)} < \arctan u` (`arctan_gt_pi_mul_div_of_one_lt`), so `\theta_0 < \angle ABC < \pi/2` holds for all non-isosceles right triangles with `a < b`; consequently `\angle ABC \in [\pi/4, \theta_0]` is only realized in the isosceles case `a = b` (`\angle ABC = \theta_0 = \pi/4`).
- **Counterexample and repaired formalization** (`Papers/arxiv_2108_07725/Theorems.lean`):
  - `counterexample_thm_tPyth` exhibits the `30°-60°-90°` right triangle `rightTriangle306090` in `EuclideanSpace ℝ (Fin 2)` with `A = (1, \sqrt{3})`, `B = (0, 0)`, `C = (1, 0)` (`a = 1 \le b = \sqrt{3}`, `\theta_0 = \frac{\pi \sqrt{3}}{2(1 + \sqrt{3})} < \frac{\pi}{3} = \angle ABC < \frac{\pi}{2}`), where `\lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2 = \frac{5\pi^2}{9} < \frac{16\pi^2}{27} = \lvert\widetilde{AB}\rvert^2`, giving a counterexample to the stated direction `\lvert\widetilde{AB}\rvert^2 < \lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2`.
  - `tPythPoly_sign` and `IsRightAtC.tPythPoly_eq_of_sideBC_le_sideCA` formalize the exact polynomial sign analysis from the proof, and `right_pythagorean_ineq`, `right_pythagorean_strict_of_ne`, and `right_pythagorean_eq_iff` establish the sharp inequality `\lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2 \le \lvert\widetilde{AB}\rvert^2` for all right-angled bulging triangles with equality if and only if `\lvert\overline{BC}\rvert = \lvert\overline{CA}\rvert`.

## Source & Attribution

- **Title**: *Bulging Triangles: Generalization of Reuleaux Triangles*
- **Author(s)**: Norihiro Someyama
- **Copyright**: Copyright © 2021 Norihiro Someyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07725 (`arXiv:2108.07725v1`); Global Journal of Advanced Research on Classical and Modern   Geometries, ISSN: 2284-5569, Vol.10 (2021), Issue 2, pp.166-177
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and remarks in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Coverage**: All formalizable definitions, propositions, theorems, and remarks in `_arXiv__Bulging_Triangle.tex` (`arXiv:2108.07725v1`) are formalized with full proofs. In Theorem 2.2 (``), the paper's proof correctly determines the sign of the auxiliary quadratic `F(t)` while the theorem statement reverses the two inequality signs; both the sharp repaired Pythagorean inequality (and equality characterization) and an explicit `30°-60°-90°` counterexample refuting the stated direction are formalized (see `## Formalization Notes`). Open future questions in Section 3 (area of a general bulging triangle and circumcircle inscription beyond right-angled triangles) are not theorems of the paper.
- **Canonical carriers**: Euclidean triangles, perpendicular bisectors, midpoints, angles, spheres, and closed disks are represented using `Affine.Triangle ℝ P`, `AffineSubspace.perpBisector`, `midpoint ℝ`, `EuclideanGeometry.angle`, `Metric.sphere`, and `Metric.closedBall` over an arbitrary real inner product torsor `(V, P)` (and `EuclideanSpace ℝ (Fin 2)` for the explicit `30°-60°-90°` counterexample).

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2.1 (`_arXiv__Bulging_Triangle.tex:115–169`), Remark 2.1 | Perpendicular-bisector `AB`-, `BC`-, `CA`-centers (`P, Q, R`), uniqueness on the remaining sides, radii (`r_{AB}, r_{BC}, r_{CA}`), central angles, round-edge arc lengths (`\lvert\widetilde{AB}\rvert, \lvert\widetilde{BC}\rvert, \lvert\widetilde{CA}\rvert`), and specialization to equilateral triangles (Reuleaux triangles) | `Papers.arxiv_2108_07725.Basic` (`sideCenter`, `abCenter`, `bcCenter`, `caCenter`, `sideCenter_mem_perpBisector`, `eq_sideCenter_of_mem_perpBisector_of_wbtw`, `abRadius`, `abCentralAngle`, `abEdgeLength`, `equilateral_centers`), `Papers.arxiv_2108_07725.Properties` (`equilateral_edgeLength`) |
| Proposition 2.1 (``, lines `174–189`) | For a non-obtuse triangle, the `AB`-center `P` lies on the longer of the remaining two sides `\overline{BC}` and `\overline{CA}` (and strictly in the interior when `\angle ABC \ne \angle BAC`) | `Papers.arxiv_2108_07725.Basic` (`abCenter_mem_longer_side`, `abCenter_sbtw_bc_of_angleB_lt_angleA`, `abCenter_sbtw_ca_of_angleA_lt_angleB`) |
| Proposition 2.2 (``, lines `194–209`) | Planar bulging triangle region is convex when `\triangle ABC` is acute or right-angled, and non-convex when `\triangle ABC` is obtuse, via the closed-disk intersection characterization | `Papers.arxiv_2108_07725.Convexity` (`IsAffineConvex`, `triangleBulgingRegion`, `bulgingTriangleRegion`, `isNonObtuse_bulgingTriangleRegion_eq`, `bulgingTriangleRegion_isAffineConvex_of_acute`, `bulgingTriangleRegion_isAffineConvex_of_right`, `bulgingTriangleRegion_not_isAffineConvex_of_obtuse`, `prop_BTconv_iff_isNonObtuse`, `prop_BTconv_acute`, `prop_BTconv_right`, `prop_BTconv_obtuse`, `prop_BTconv_iff_convex`) |
| Definition 2.1 (lines `215–221`) | Right-angled bulging triangle `\triangle_{R} BCA` (`\angle BCA = \pi / 2`) and isosceles right-angled bulging triangle (`\lvert\overline{BC}\rvert = \lvert\overline{CA}\rvert`) | `Papers.arxiv_2108_07725.Basic` (`IsRightAtC`, `IsIsoscelesRightAtC`) |
| Proposition 2.3 (``, lines `226–280`) | Round-edge length ratios `\sqrt{2} : 1 : 1` for `\angle ABC = \pi / 4` and `4 : \sqrt{3} : 2\sqrt{3}` for `\angle ABC = \pi / 3` in `\triangle_{R} BCA` | `Papers.arxiv_2108_07725.Properties` (`prop_edgeratio_one`, `prop_edgeratio_two`, `prop_edgeratio_two_div`) |
| Proposition 2.4 (lines `285–314`) | Isosceles symmetry: `\angle ABC = \angle BCA` (equivalently `\lvert\overline{AB}\rvert = \lvert\overline{CA}\rvert`) implies `\lvert\widetilde{AB}\rvert = \lvert\widetilde{CA}\rvert` | `Papers.arxiv_2108_07725.Properties` (`isosceles_abRadius_eq_caRadius`, `isosceles_abCentralAngle_eq_caCentralAngle`, `isosceles_edgeLength_eq`, `isosceles_edgeLength_eq_of_side_eq`) |
| Proposition 2.5 (``, lines `316–399`) | Angle-length monotonicity: `0 < \angle ABC < \angle BCA \le \pi / 2` implies `\lvert\widetilde{CA}\rvert < \lvert\widetilde{AB}\rvert` via strict anti-monotonicity of `\theta \mapsto (\pi - 2\theta) / (2\cos\theta)` | `Papers.arxiv_2108_07725.Properties` (`edgeScale`, `edgeScale_strictAntiOn`, `prop_ang_leng`) |
| Proposition 2.6 (lines `404–419`) | Converse under minimum interior angle `\angle BAC`: `\lvert\widetilde{CA}\rvert < \lvert\widetilde{AB}\rvert` implies `\angle ABC < \angle BCA` | `Papers.arxiv_2108_07725.Properties` (`prop_ang_leng_converse_of_le`, `prop_ang_leng_converse`) |
| Theorem 2.1 (``, lines `427–490`) | Strict round-edge triangle inequality `\lvert\widetilde{AB}\rvert < \lvert\widetilde{BC}\rvert + \lvert\widetilde{CA}\rvert` (and all three cyclic permutations) for every non-obtuse bulging triangle | `Papers.arxiv_2108_07725.Theorems` (`cos_mul_pi_div_two_le_edgeScale`, `thm_BTtriineq`, `thm_BTtriineq_all`) |
| Theorem 2.2 (``, lines `494–608`) | Right-angled Pythagorean inequality `\lvert\widetilde{BC}\rvert^2 + \lvert\widetilde{CA}\rvert^2 \le \lvert\widetilde{AB}\rvert^2`, equality iff `\triangle ABC` is isosceles right-angled, auxiliary quadratic sign analysis, and `30°-60°-90°` counterexample to the stated reversed signs | `Papers.arxiv_2108_07725.Theorems` (`tPythPoly`, `tPythPoly_sign`, `IsRightAtC.tPythPoly_eq_of_sideBC_le_sideCA`, `arctan_gt_pi_mul_div_of_one_lt`, `right_pythagorean_ineq`, `right_pythagorean_eq_iff`, `right_pythagorean_strict_of_ne`, `counterexample_thm_tPyth`) |
| Remark 2.2 (``, lines `610–645`) | Trigonometric proof of the round-edge triangle inequality for `\triangle_{R} BCA` via strict monotonicity of `x \mapsto x / \sin x` on `(0, \pi / 2]` | `Papers.arxiv_2108_07725.Theorems` (`div_sin_strictMonoOn`, `div_sin_lt_pi_div_two`, `rem_tPtT`) |
| Theorem 2.3 (``, lines `652–723`), Remark 2.3 (lines `725–733`) | Circumcircle inscription of `\triangle_{R} BCA` in the circle centered at the hypotenuse midpoint `M` of radius `\lvert\overline{AM}\rvert`, antipodal witness `X` with `\lvert\overline{AP}\rvert < \lvert\overline{XP}\rvert`, and equivalence to `a + b > \sqrt{a^2 + b^2}` | `Papers.arxiv_2108_07725.Theorems` (`IsRightAtC.dist_midpoint_abCenter_eq_of_sideBC_le_sideCA`, `thm_RBTcirc`, `rem_RBTcirc_triangle_ineq_essence`) |

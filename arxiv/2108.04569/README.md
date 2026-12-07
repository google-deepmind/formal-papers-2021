# Curvature properties of Riemannian manifolds with skew-circulant structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iva Dokuzova, *Curvature properties of Riemannian manifolds with skew-circulant structures*, `arXiv:2108.04569v1` (*Balkan J. Geom. Appl.* 27(1), 2022, 50–62).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Iva Dokuzova, *Curvature properties of Riemannian manifolds with skew-circulant structures* (`arXiv:2108.04569v1`, `main.tex`), together with the repaired formalizations and counterexamples in `Papers/arxiv_2108_04569/`.

---

### 1. Orbit Placement of $R_{2313}$ in Proposition 3.1 (``, Equation `\eqref{L2}`)

* **Source location**: Section 3 (``), Proposition 3.1 (``), Equation `\eqref{L2}` (`main.tex`, lines 164–170).
* **Printed statement**: Equation `\eqref{L2}` partitions the 20 independent components of the Riemann curvature tensor in a right skew-circulant frame $\{e_1, e_2, e_3, e_4\}$ ($Se_1 = -e_4$, $Se_2 = e_1$, $Se_3 = e_2$, $Se_4 = e_3$) into six groups, grouping $R_{2313}$ on line 3 with $R_{1213}$:
  $$R_{1213} = R_{2414} = R_{2423} = R_{1334} = R_{2313},$$
  and printing three components on line 6:
  $$R_{1224} = R_{1413} = R_{2434}.$$
* **Note**: Under the curvature invariance condition $R(Sx, Sy, Sz, Su) = R(x, y, z, u)$ (`\eqref{R}`), applying $S$ successively to $(e_1, e_2, e_2, e_4)$ yields:
  $$\begin{aligned}
  R(Se_1, Se_2, Se_2, Se_4) &= R(-e_4, e_1, e_1, e_3) = R(e_1, e_4, e_1, e_3) = R_{1413}, \\
  R(Se_1, Se_4, Se_1, Se_3) &= R(-e_4, e_3, -e_4, e_2) = R(e_2, e_4, e_3, e_4) = R_{2434}, \\
  R(Se_2, Se_4, Se_3, Se_4) &= R(e_1, e_3, e_2, e_3) = R(e_2, e_3, e_1, e_3) = R_{2313}.
  \end{aligned}$$
  Thus $R_{2313}$ lies in the four-element $S$-orbit of $R_{1224}$, whereas the $S$-orbit of $R_{1213}$ consists of the four components $R_{1213} = R_{2414} = R_{2423} = R_{1334}$. All subsequent Ricci and sectional curvature formulas in Sections 3 and 4 (`\eqref{system-rho}`, Proposition 3.2, Theorem 3.3, Theorem 4.2) use the true four-element orbits (`R_5` and `R_6`) and are unaffected.
* **Formal counterexample and amended theorem**:
  * **Counterexample**: [`QuadCurved4.printedL2_counterexample`](Papers/arxiv_2108_04569/NormalCoordExamples.lean) constructs a smooth ($C^\infty$) curved 4-dimensional Riemannian manifold `(QuadCurved4 0, g, S)` satisfying `\eqref{R}` (`HasCurvatureInvarianceAt`) at the origin with $R_{1213}(0) = -1/1024 \neq 0 = R_{2313}(0)$, giving a counterexample to `PrintedL2CurvatureComponents`.
  * **Formalized statement**: [`hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents`](Papers/arxiv_2108_04569/AlmostEinstein.lean) proves the exact equivalence between full $S$-invariance `\eqref{R}` (`HasCurvatureInvarianceAt`) and the corrected six-orbit component system `HasSkewCirculantCurvatureComponents`.

---

### 2. Typographical Notation in Proposition 4.4 (``, Equation `\eqref{3.21*}`)

* **Source location**: Section 4 (``), Proposition 4.4 (``), Equation `\eqref{3.21*}` (`main.tex`, lines 537–546).
* **Printed statement**: Line 2 of `\eqref{3.21*}` prints
  $$k(x, S^{2}x) = S(Sx, S^{3}x) = 2(1 - \cos^{2}\varphi)k(x, Sx).$$
* **Discrepancy and amended statement**: `S(Sx, S^{3}x)` is a typographical slip for the sectional curvature $k(Sx, S^{3}x)$, as confirmed by `\eqref{3.31}` in Theorem 4.1 (`k(x, S^{2}x) = k(Sx, S^{3}x)`) and the proof of Proposition 4.4 (`R(x, S^{2}x, x, S^{2}x) = R(Sx, S^{3}x, Sx, S^{3}x) = 2R(x, Sx, x, Sx)`).
  * **Formalized statement**: [`planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt`](Papers/arxiv_2108_04569/SectionalCurvature.lean) formalizes the corrected identity $k(x, S^2x) = k(Sx, S^3x) = 2(1 - \cos^2 \varphi) k(x, Sx)$.

## Source & Attribution

- **Title**: *Curvature properties of Riemannian manifolds with skew-circulant structures*
- **Author(s)**: Iva Dokuzova
- **Copyright**: Copyright © 2021 Iva Dokuzova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04569 (`arXiv:2108.04569`); *Balkan J. Geom. Appl.* 27(1), 2022, 50–62
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized content**: All definitions, structural lemmas, propositions, theorems, corollaries, and examples from Sections 2, 3, and 4 of `arXiv:2108.04569v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
* **Canonical carriers**: Built directly on `TauCeti`'s smooth Riemannian manifold, Levi-Civita connection, Riemann/Ricci/scalar/sectional curvature, almost complex structure (`SmoothAlmostComplexStructure`), and coercive metric APIs (`TauCeti.Geometry.Manifold.Riemannian.*`, `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.*`, `TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic`).
* **Sign convention note**: Following `TauCeti`, the curvature operator is $R(x, y)z = \nabla_x \nabla_y z - \nabla_y \nabla_x z - \nabla_{[x,y]} z$ and the $(0, 4)$ tensor is $R(x, y, z, u) = g(R(x, y)z, u)$, matching Dokuzova's convention; the plane curvature $k(x, y) = R(x, y, x, y) / (g(x, x)g(y, y) - g(x, y)^2)$ of `\eqref{3.3}` equals the negative of `CovariantDerivative.sectionalCurvature`.

## Module Guide (`namespace Papers.arxiv_2108_04569`)

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`SkewCirculantAlgebra.lean`](Papers/arxiv_2108_04569/SkewCirculantAlgebra.lean) | §2 (`\eqref{S}`, `\eqref{q4}`, `\eqref{2.1}`, `\eqref{metricf}`, `\eqref{metricg}`, `\eqref{g-tilde}`) | `skewCirculantMatrix`, `skewCirculantGram`, `skewCirculantGramInv`, `assocSkewCirculantGram`, `assocSkewCirculantGramInv`, `IsSkewCirculantFrame`, `assocMetric`, `nondegenerate_assocMetric`, `bilinFormTrace_assocMetric` |
| [`SBasisAngles.lean`](Papers/arxiv_2108_04569/SBasisAngles.lean) | §2 & §3.1 (`\eqref{ugli}`, `\eqref{inequalities}`, $S$-bases) | `InducesSBasis`, `angle_apply_apply_sq`, `angle_self_apply_cube`, `inducesSBasis_iff_angle`, `orthonormal_sBasis_iff`, `exists_orthonormal_sBasis`, `angle_sq_add_apply_eq_pi_div_three`, `angle_sq_sub_apply_eq_two_pi_div_three` |
| [`SkewCirculantManifold.lean`](Papers/arxiv_2108_04569/SkewCirculantManifold.lean) | §2 (`\eqref{S}`, `\eqref{2.1}`, `\eqref{R}`, `\eqref{R1}`, Gray's $\mathcal{L}_3$ class) | `SmoothSkewCirculantStructure`, `associatedAlmostComplex` ($J = S^2$), `IsParallelSkewCirculant`, `HasPartialCurvatureInvariance`, `HasCurvatureInvariance`, `HasGrayL3Identity`, `IsParallelSkewCirculant.hasPartialCurvatureInvariance`, `HasPartialCurvatureInvarianceAt.hasCurvatureInvarianceAt`, `HasCurvatureInvariance.hasGrayL3Identity_associatedAlmostComplex` |
| [`AlmostEinstein.lean`](Papers/arxiv_2108_04569/AlmostEinstein.lean) | §3 & §3.1 (Prop. 3.1, Prop. 3.2, Thm. 3.3, Cor. 3.4, Thm. 3.5, Cor. 3.6) | `HasSkewCirculantCurvatureComponents`, `PrintedL2CurvatureComponents`, `hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents`, `ricciTensor_components_of_hasCurvatureInvarianceAt`, `associatedScalarCurvature`, `IsEinstein`, `IsAlmostEinstein`, `isAlmostEinstein_of_hasCurvatureInvariance`, `associatedScalarCurvature_eq_zero_of_isEinsteinAt`, `ricciCurvature_sBasis_eq`, `ricciCurvature_sBasis_eq_of_isEinsteinAt` |
| [`SectionalCurvature.lean`](Papers/arxiv_2108_04569/SectionalCurvature.lean) | §4 (Thm. 4.1, Thm. 4.2, Thm. 4.3, Prop. 4.4, Thm. 4.5) | `planeCurvature`, `planeCurvature_eq_neg_sectionalCurvature`, `planeCurvature_sBasis_eq`, `planeCurvature_orthonormalSBasis_formula`, `planeCurvature_angle_pi_div_three_two_pi_div_three`, `planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt`, `planeCurvature_orthonormalSBasis_of_hasPartialCurvatureInvarianceAt` |
| [`SolvableG45.lean`](Papers/arxiv_2108_04569/SolvableG45.lean) | §3.2 (`\eqref{lie}`, `\eqref{g}`, `\eqref{rlamda}`, Prop. 3.7) | `SolvableG45`, `SolvableG45.riemannianMetric`, `SolvableG45.frame`, `SolvableG45.skewCirculantStructure`, `SolvableG45.leviCivitaConnection_const_apply`, `SolvableG45.riemannCurvatureTensor_frame_one_one`, `SolvableG45.hasCurvatureInvariance_one_one`, `SolvableG45.not_hasPartialCurvatureInvariance_one_one`, `SolvableG45.isEinstein_and_scalars_one_one` |
| [`NormalCoordMetric.lean`](Papers/arxiv_2108_04569/NormalCoordMetric.lean) | §3 & §4 (Normal-coordinate $C^\infty$ metric & origin curvature) | `QuadCurved4`, `QuadCurved4.riemannianMetric`, `QuadCurved4.skewCirculantStructure`, `QuadCurved4.origin`, `QuadCurved4.originFrame`, `QuadCurved4.riemannCurvatureTensor_origin_eq` |
| [`NormalCoordExamples.lean`](Papers/arxiv_2108_04569/NormalCoordExamples.lean) | §3 & §4 (Formalization notes counterexample & curved `\eqref{R1}` witness) | `QuadCurved4.printedL2_counterexample`, `QuadCurved4.curved_partialCurvatureInvariance_witness` |

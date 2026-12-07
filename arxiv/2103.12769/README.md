# Formalization of `arXiv:2103.12769v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mono-monostatic polyhedra with uniform point masses have at least 8 vertices* by Sándor Bozóki, Gábor Domokos, Flórián Kovács, and Krisztina Regős (`arXiv:2103.12769v1`, 2021-03-23).

## Formalization Notes

The notes below record two mathematical discrepancies encountered when formalizing the compiled LaTeX source of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic polyhedra with uniform point masses have at least 8 vertices* (`arXiv:2103.12769v1`, `main.tex` and `appendix1.tex`–`appendix4.tex`). Neither discrepancy affects the validity of the main theorems (Theorem 2, Theorem 3, Lemma 8, Corollary 3, Theorem 1, Lemma 1, Proposition 1, Proposition 2), all of which are proved faithfully under standard Lean axioms.

---

### 1. Right-angle boundary degeneracies in vertex and face shadowing

- **Source locations**: `main.tex:215`, `main.tex:259-264` (Lemma 2), `main.tex:284-286` (Lemma 3), `main.tex:300-307` (Definition 4), `main.tex:325-331` (Lemma 4), `main.tex:354-356` (Lemma 5), `main.tex:361-368` (Definition 6), and `main.tex:402-404` (Lemma 7).
- **Note**: In `main.tex:215`, the standing genericity assumption requires pairwise distinct vertex distances from the center of mass ($|\mathbf{r}_i| \ne |\mathbf{r}_j|$ for $i \ne j$). This condition does not rule out right-angled vertex pairs satisfying $(\mathbf{r}_i - \mathbf{r}_j) \cdot \mathbf{r}_i = 0$ (nor, in the dual face setting, right-angled face-vector pairs satisfying $(\mathbf{q}_j - \mathbf{q}_i) \cdot \mathbf{q}_j = 0$).
  - When $(\mathbf{r}_i - \mathbf{r}_j) \cdot \mathbf{r}_i = 0$ and $(\mathbf{r}_i - \mathbf{r}_k) \cdot \mathbf{r}_i > 0$ for all $k \notin \{i, j\}$, vertex $p_i$ is not strictly shadowed by any other vertex (Lemma 2 requires strict inequality $< 0$), and row $i$ of $\mathbf{S}(P)$ has entry $s_{i,j} = 0$ rather than $\pm 1$. Yet $p_j$ lies on the support hyperplane orthogonal to $\mathbf{r}_i$ through $p_i$, so $p_i$ is a *degenerate* unstable equilibrium rather than a nondegenerate one (Definition 1). Thus Lemma 3 (read for nondegenerate equilibria) and the strict `-1` statement of Lemma 7 do not hold under $|\mathbf{r}_i| \ne |\mathbf{r}_j|$ alone.
  - Symmetrically, when $(\mathbf{q}_j - \mathbf{q}_i) \cdot \mathbf{q}_j = 0$ and $(\mathbf{q}_k - \mathbf{q}_i) \cdot \mathbf{q}_k > 0$ for all $k \notin \{i, j\}$, facet $f_i$ is not strictly shadowed by any other facet (Lemma 4), yet the orthogonal projection of $o$ onto $\mathrm{aff}(f_i)$ lies on the relative boundary $\mathrm{bd}(f_i)$, making $f_i$ a degenerate rather than nondegenerate stable equilibrium (Definition 2).
- **Compiling counterexamples**:
  - **Vertex case** (`Papers.arxiv_2103_12769.degenerateEquilibriumTetrahedron_witness` in `Basic.lean`): the non-degenerate 3D tetrahedron in $\mathbb{R}^3$ with vertices $(1, 0, 0)$, $(1, 1, 0)$, $(-1, 1, 2)$, $(-1, -2, -2)$ has 0-skeleton and volume centroid $0 \in \mathrm{int}(P)$ and pairwise distinct vertex distances $1 < \sqrt{2} < \sqrt{6} < 3$. Vertex $p_0 = (1, 0, 0)$ satisfies $(\mathbf{r}_0 - \mathbf{r}_j) \cdot \mathbf{r}_0 \ge 0$ for all $j \ne 0$ (with equality for $j = 1$), so it is strictly shadowed by no other vertex and is a weak unstable equilibrium (`IsWeakUnstableEquilibrium`), yet fails to be a nondegenerate unstable equilibrium (`¬ IsUnstableEquilibrium`).
  - **Dual face case** (`Papers.arxiv_2103_12769.degenerateStableTetrahedron_witness` in `LowerBound.lean`): the non-degenerate 3D tetrahedron in $\mathbb{R}^3$ with vertices $(-3, 4, -9)$, $(1, -4, 7)$, $(1, 0, -1)$, $(1, 0, 3)$ has centroid $0 \in \mathrm{int}(P)$, pairwise distinct vertex distances $\sqrt{2} < \sqrt{10} < \sqrt{66} < \sqrt{106}$, and pairwise distinct face distances $1/\sqrt{6} < 1/\sqrt{5} < 1/\sqrt{2} < 1$. Facet $f_0$ (in the plane $x = 1$) satisfies $(\mathbf{q}_j - \mathbf{q}_0) \cdot \mathbf{q}_j \ge 0$ for all $j \ne 0$ (with equality for $j = 1$, where $\mathbf{q}_1 = (1/2, 1/2, 0)$), so it is strictly shadowed by no other facet and carries a weak stable equilibrium (`IsWeakStableEquilibrium`), yet its projection $(1, 0, 0) = \frac{3}{4}v_2 + \frac{1}{4}v_3$ lies on an edge of $f_0$, so `¬ IsStableEquilibrium`.
- **Resolution in Lean**:
  - Theorem 2 (`unstableEquilibriumCount_eq_sum_floor`) and Theorem 3 (`stableEquilibriumCount_eq_sum_floor`) hold **unconditionally** without any genericity hypothesis, because $\mathrm{sign}(0) = 0$ keeps the off-diagonal row sum $\le V - 2$ (resp. $\le F - 2$), so degenerate equilibria contribute $0$ to the floor sum.
  - Both the unconditional weak-shadowing characterizations (`isUnstableEquilibrium_iff_forall_not_weakVertexShadows`, `isStableEquilibrium_iff_forall_not_weakFaceShadows`, `exists_weakVertexShadows_of_isMonoUnstable`) and the strict-shadowing characterizations under explicit right-angle nondegeneracy (`isUnstableEquilibrium_iff_forall_not_vertexShadows_of_nondeg`, `isStableEquilibrium_iff_forall_not_faceShadows_of_nondeg`, `exists_vertexShadowingMatrix_neg_one_of_isMonoUnstable`) are proved. All downstream nonexistence results (Sections 3–5, Corollary 3, Theorem 1, Lemma 1) use the weak shadowing inequalities $(\mathbf{r}_i - \mathbf{r}_j)\cdot \mathbf{r}_i \le 0$ (matching Eq. (13)) and therefore hold unconditionally for all convex polytopes.

---

### 2. Sign/index slip in the prose elimination of System `(25)`

- **Source locations**: `main.tex:629-639` (Eq. (25)) and `main.tex:654-660` (subsubsection proof of System (25)).
- **Note**: After establishing $r_{2,1} \ge 0$, $r_{3,1} < 0$, $r_{4,1} < 0$, $r_{3,2} r_{4,2} < 0$, and $r_{3,3} r_{4,3} < 0$, the prose at `main.tex:658-659` writes *"Since we already showed that $r_{2,1} r_{4,1} < 0$, substituting into `(25)(c)` yields a contradiction."* However, inequality `(25)(c)` is
  $$r_{4,1}^2 + r_{4,2}^2 + r_{4,3}^2 \le r_{3,1} r_{4,1} + r_{3,2} r_{4,2} + r_{3,3} r_{4,3},$$
  whose first term on the right-hand side is $r_{3,1} r_{4,1} > 0$, not $r_{2,1} r_{4,1} < 0$. The first-coordinate conditions do not prevent $r_{4,1}^2 < r_{3,1} r_{4,1}$, so `(25)(c)` cannot be contradicted purely by sign comparison of its three right-hand terms.
- **Compiling counterexample to the quoted step**: `Papers.arxiv_2103_12769.system52_first_coord_ineq_satisfiable` in `Tetrahedron.lean` exhibits $(r_{2,1}, r_{3,1}, r_{4,1}) = (\tfrac{1}{2}, -\tfrac{4}{5}, -\tfrac{7}{10})$, which satisfies $|r_{i,1}| < 1$, $r_{2,1} \ge 0$, $1 + r_{2,1} + r_{3,1} + r_{4,1} = 0$, $r_{3,1} < 0$, $r_{4,1} < 0$, and $r_{2,1} r_{4,1} < 0$, yet has $0 < r_{3,1} r_{4,1} = \tfrac{14}{25}$ and $r_{4,1}^2 = \tfrac{49}{100} < \tfrac{14}{25} = r_{3,1} r_{4,1}$.
- **Resolution in Lean**: Eq. (25) is indeed unsolvable (and Lemma 8 stands unchanged). In `Tetrahedron.lean`, `not_tetraSystem52` proves unsolvability directly via the positive weighted combination $2\cdot\text{(a)} + 3\cdot\text{(b)} + \text{(c)}$, which after substituting `(25)(d)–(f)` simplifies to the strictly positive sum of squares
  $$5\!\left(r_{3,1} + \frac{3}{10}\right)^2 + \frac{11}{20} + 3 r_{2,1}^2 + 3 r_{2,2}^2 + 5 r_{3,2}^2 + 5 r_{3,3}^2 > 0$$
  (without even needing Eq. (16)). This also agrees with the rational certificate $(c_2, c_3, c_4) = (44, 84, 26)$ in `appendix1.tex`.

---

### Notational notes

- In `appendix1.tex`–`appendix4.tex`, the $V - 2$ parent-index columns are labeled $i = 2, \dots, V - 1$ in the table headers, whereas the unique choice $j = 1$ for $i = 2$ is omitted and the $V - 2$ printed columns carry the parent choices $j \in \{1, \dots, i - 1\}$ for vertices $i = 3, \dots, V$. All $6 + 24 + 120 + 720 = 870$ rows of Appendices 1–4 match their exact rational $\min f$ values under this indexing.

## Source & Attribution

- **Title**: *Mono-monostatic polyhedra with uniform point masses have at least 8 vertices*
- **Author(s)**: Sándor Bozóki, Gábor Domokos, Flórián Kovács, Krisztina Regős
- **Copyright**: Copyright © 2021 Sándor Bozóki, Gábor Domokos, Flórián Kovács, Krisztina Regős (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12769 (`arXiv:2103.12769v1`, 2021-03-23); DOI: https://doi.org/10.1016/j.ijsolstr.2021.111276; International Journal of Solids and Structures, vol. 234-235, paper 111276, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This is a **complete formalization** of all mathematical definitions, lemmas, propositions, theorems, corollaries, and exact rational certificates in Sections 1–6 and Appendices 1–4 of `{main,appendix1,appendix2,appendix3,appendix4}.tex`. Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `native_decide`, and zero extra axioms or megatheorems.

All statements are formulated on canonical geometric and convex-analytic carriers:
- convex polytopes `Convex.IsPolytope P`, full-dimensionality `Convex.IsFullDimensional P`, extreme points `P.extremePoints ℝ`, and facets `Convex.IsFacet P F` in real inner product spaces `InnerProductSpace ℝ E` (specializing to `EuclideanSpace ℝ (Fin 3)` for 3D statements),
- simplices `Affine.Simplex ℝ E d`, centroids `s.centroid`, opposite faces `s.faceOpposite`, altitudes `s.altitudeFoot`, heights `s.height`, volumes `s.volume`, angles `InnerProductGeometry.angle`, and Bochner volume centroids `(volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x`,
- real symmetric quadratic forms and positive-definite Hessians `Matrix.PosDef`, verified in the Lean kernel by an exact gcd-normalized integer Schur-complement procedure combined with canonical rooted-tree isomorphism (`RTree`, OEIS A000081),
- minimal vertex and facet numbers $V^U_h, V^S_h, V^*_h, F^U_h, F^S_h, F^*_h$ in `ℕ∞` (avoiding `ℕ` empty-infimum defaults), accompanied by direct universal lower bounds on `(P.extremePoints ℝ).ncard`.

See `## Formalization Notes` for two verified statement/proof-step discrepancies in the source preprint together with compiling counterexamples on non-degenerate 3D tetrahedra.

## Module Structure

All declarations live in `namespace Papers.arxiv_2103_12769` and are exported via `Papers/arxiv_2103_12769.lean`:

| Module | Sections | Contents |
|:--- |:--- |:--- |
| `Basic.lean` | §2.1–2.2 | `vertexVec`, `IsUnstableEquilibrium`, `unstableEquilibriumCount`, strict/weak vertex shadowing (Lemma 2, Corollary 1, Lemma 3), `vertexShadowingMatrix` (Definition 4), exact floor-sum formula `unstableEquilibriumCount_eq_sum_floor` (Theorem 2), and `degenerateEquilibriumTetrahedron_witness`. |
| `FaceShadowing.lean` | §2.1, §2.3 | `faceProj`, `faceVec`, `IsStableEquilibrium`, `stableEquilibriumCount`, strict/weak face shadowing (Lemma 4, Corollary 2, Lemma 5), `faceShadowingMatrix` (Definition 6), and dual floor-sum formula `stableEquilibriumCount_eq_sum_floor` (Theorem 3). |
| `Algorithm.lean` | §3 | `zeroSkeletonCentroid`, `IsFarthestVertex` (Definition 7), `isUnstableEquilibrium_of_isFarthestVertex` (Lemma 6), `IsMonoUnstable`, Lemma 7, `ShadowingSystem` (Definition 8, `card_shadowingSystem` $= (V-1)!$), `IsZeroSkeletonBalanced`, `SatisfiesShadowingSystem`, `HasInitialConditions3D` (Eq. (15)), and 3D rigid-motion normalization (Eq. (16)). |
| `Tetrahedron.lean` | §4 | Explicit `(3, 0, 4)` coordinate systems `TetraSystem47`–`TetraSystem52` (Eqs. (20)–(25)), elementary proofs `not_tetraSystem47`–`not_tetraSystem52` (with repaired sum-of-squares proof for Eq. (25) and counterexample `system52_first_coord_ineq_satisfiable`), and nonexistence of mono-unstable 0-skeletal and homogeneous tetrahedra (Lemma 8). |
| `QuadraticCert.lean` | §5 | Eliminated configuration `eliminatedVec` (Eq. (26)), `weightedShadowForm` (Eq. (29)), `shadowQuadMatrix`, 3D reduced function `reducedShadowFunc3D`, Hessian `shadowHessian3D`, equivalence `posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos`, integer Schur-complement verifier `checkSchurPD`, and rooted-tree canonicalization `exists_perm_eq_sorted_tree` / `no_balanced_solution_of_cert_all_trees`. |
| `LowerBound.lean` | §1.2–1.3, §5, App. 1–4 | Verbatim Appendix 1–4 integer weight certificates (`appendix1Cert`–`appendix4Cert`, covering all `4 + 9 + 20 + 48 = 81` canonical rooted trees and hence all `6 + 24 + 120 + 720 = 870` shadowing systems for $V \in \{4, 5, 6, 7\}$, plus $V \in \{2, 3\}$), Corollary 3, Hessian positivity theorem, minimal counts and Eq. (1), Theorem 1 ($V^U_0 \ge 8$), Lemma 1 ($V^*_0 \ge 8$), and `degenerateStableTetrahedron_witness`. |
| `DualSimplex.lean` | §1.2, §6.1 | `simplex_volumeCentroid_eq_centroid`, `simplex_median_ratio`, `simplexFacetUnitNormal`, `simplexFacetAreaNormal`, `norm_areaNormal_mul_norm_faceVec_centroid` (Eq. (31)), `DawsonTipping`, Proposition 1, `IsDualZeroSkeleton` (Definition 9, Eq. (34)), Minkowski balance `sum_simplexFacetAreaNormal_eq_zero`, Lemoine center `dualZeroSkeletonCenter`, and Proposition 2. |

## Source Correspondence

| Source item (`main.tex` / Appendices) | Lean declaration(s) |
|:--- |:--- |
| Eq. (1) (`main.tex:159-161`) | `minVerticesMonoUnstable_le_minVerticesMonoMonostatic`, `minVerticesMonoStable_le_minVerticesMonoMonostatic`, `minFacetsMonoUnstable_le_minFacetsMonoMonostatic`, `minFacetsMonoStable_le_minFacetsMonoMonostatic` |
| Theorem 1 (`main.tex:171-173`): $V^U_0 \ge 8$ | `eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton`, `eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton_3D`, `eight_le_minVerticesMonoUnstable_zeroSkeleton` |
| Lemma 1 (`main.tex:175-177`): $V^*_0 \ge 8$ | `eight_le_card_vertices_of_isMonoMonostatic_zeroSkeleton_3D`, `eight_le_minVerticesMonoMonostatic_zeroSkeleton` |
| Definition 1 (`main.tex:217-220`) | `IsUnstableEquilibrium`, `IsWeakUnstableEquilibrium`, `IsDegenerateUnstableEquilibrium`, `unstableEquilibriumCount`, `unstableEquilibriumCount_le_card_vertices` |
| Theorem 2 (`main.tex:225-229`) | `unstableEquilibriumCount_eq_sum_floor` |
| Definition 2 (`main.tex:235-238`) | `IsStableEquilibrium`, `IsWeakStableEquilibrium`, `IsDegenerateStableEquilibrium`, `stableEquilibriumCount`, `stableEquilibriumCount_le_card_facets` |
| Theorem 3 (`main.tex:240-245`) | `stableEquilibriumCount_eq_sum_floor` |
| Lemmas 2, 3, Cor. 1, Def. 4 (`main.tex:255-307`) | `VertexShadows`, `WeakVertexShadows`, `norm_lt_of_vertexShadows`, `norm_lt_of_weakVertexShadows`, `vertexShadows_trichotomy`, `isUnstableEquilibrium_iff_forall_not_weakVertexShadows`, `isUnstableEquilibrium_iff_forall_not_vertexShadows_of_nondeg`, `vertexShadowingMatrix` |
| Lemmas 4, 5, Cor. 2, Def. 6 (`main.tex:322-368`) | `FaceShadows`, `WeakFaceShadows`, `norm_lt_of_faceShadows`, `norm_lt_of_weakFaceShadows`, `isStableEquilibrium_iff_forall_not_weakFaceShadows`, `isStableEquilibrium_iff_forall_not_faceShadows_of_nondeg`, `faceShadowingMatrix` |
| Def. 7, Lemma 6, Lemma 7 (`main.tex:391-408`) | `IsFarthestVertex`, `exists_isFarthestVertex`, `isUnstableEquilibrium_of_isFarthestVertex`, `one_le_unstableEquilibriumCount`, `IsMonoUnstable`, `exists_weakVertexShadows_of_isMonoUnstable`, `exists_vertexShadowingMatrix_neg_one_of_isMonoUnstable` |
| Def. 8, Remark 2, §3.6–3.7 (`main.tex:440-510`) | `ShadowingSystem`, `card_shadowingSystem`, `IsZeroSkeletonBalanced`, `SatisfiesShadowingSystem`, `exists_shadowingSystem_of_isMonoUnstable`, `HasInitialConditions3D`, `exists_normalized_3D_solution`, `not_isMonoUnstable_zeroSkeleton_3D_of_forall_unsolvable` |
| Section 4 Lemma 8 & Eqs. (20)–(25) (`main.tex:521-661`) | `TetraSystem47`–`TetraSystem52`, `tetraSystem_disjunction_of_normalized_3D`, `not_tetraSystem47`–`not_tetraSystem52`, `no_normalized_3D_shadowingSystem_4`, `no_monoUnstable_zeroSkeleton_4`, `no_monoUnstable_tetrahedron_zeroSkeleton`, `no_monoUnstable_tetrahedron_homogeneous` |
| Corollary 3 & Section 5 + Appendices 1–4 (`main.tex:666-729`, `appendix1–4.tex`) | `weightedShadowForm`, `reducedShadowFunc3D`, `shadowHessian3D`, `posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos`, `checkSchurPD`, `appendix1Cert`–`appendix4Cert`, `hessian_posDef_and_min_pos_of_appendix_cert`, `no_balanced_shadowingSystem_of_le_seven`, `cor_seven_no_solution_3D` |
| Proposition 1 (`main.tex:769-798`) | `simplex_volumeCentroid_eq_centroid`, `simplex_median_ratio`, `norm_areaNormal_mul_norm_faceVec_centroid`, `DawsonTipping`, `faceShadows_centroid_iff_dawsonTipping`, `faceShadows_volumeCentroid_iff_dawsonTipping` |
| Definition 9 & Proposition 2 (`main.tex:808-833`) | `IsDualZeroSkeleton`, `isDualZeroSkeleton_iff_coord_sum_eq_zero`, `sum_simplexFacetAreaNormal_eq_zero`, `dualZeroSkeletonCenter`, `dualZeroSkeletonCenter_mem_interior`, `eq_dualZeroSkeletonCenter_of_isDualZeroSkeleton`, `faceShadows_dualZeroSkeleton_iff_dawsonTipping_swap`, `faceShadows_of_isDualZeroSkeleton_iff_dawsonTipping_swap` |
